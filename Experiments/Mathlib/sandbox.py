"""Isolated execution of ``eye_corpus``.

bubblewrap is preferred.  Hosts that forbid unprivileged user namespaces use a
digest-pinned linux/arm64 Debian container with the same mounts.  Only the Lean
toolchain, the corpus binary and its loader closure, the requested Lean search
path and a per-call input directory are visible (read-only); a per-call output
directory is the only writable host path.  There is no unsandboxed fallback.
"""

import json
import os
import re
import shutil
import signal
import stat
import struct
import subprocess
import tempfile
import threading
import time
import uuid
from contextlib import contextmanager
from pathlib import Path

CORPUS_EXE = Path(".lake/build/bin/eye_corpus")
PLATFORM = "linux/arm64"
# The linux/arm64 platform manifest of debian:bookworm-slim.  It is only ever
# referenced by digest, so no local tag is created or moved.
IMAGE = "debian@sha256:898b9f95fe67a02cfcc6bf94ad4876c4294e434edc9052e858cb430c2af40ec5"
THREADS = 2
WORK_IN = "/work/in"
WORK_OUT = "/work/out"
WORK_TYPES = "/work/types.bin"
BWRAP_FLAGS = ["--unshare-net", "--unshare-pid", "--die-with-parent", "--new-session", "--clearenv", "--cap-drop", "ALL"]
DOCKER_FLAGS = [
    "--platform", PLATFORM, "--network", "none", "--read-only", "--cap-drop", "ALL",
    "--security-opt", "no-new-privileges", "--log-driver", "none", "--tmpfs", "/tmp",
]
# PID 1 of the container.  Losing the attached client (including a killed parent
# process) closes stdin, which kills the job.
DOCKER_WATCH = 'exec 3<&0; "$@" 3<&- & p=$!; { cat <&3 >/dev/null; kill -9 $p; } & wait $p'
PANIC = re.compile(rb"^(INTERNAL )?PANIC")

SELF_TEST = r"""
def writable (path : String) : IO Bool := do
  try IO.FS.writeFile path ""; return true catch _ => return false

def main (args : List String) : IO UInt32 := do
  let [secret, project, exe] := args | return 2
  let mut errors : Array String := #[]
  for path in [secret, project] do
    if ← System.FilePath.pathExists path then errors := errors.push s!"host path visible: {path}"
  for path in ["/probe", "/work/in/probe"] do
    if ← writable path then errors := errors.push s!"read-only path is writable: {path}"
  unless ← writable "/work/out/ok" do errors := errors.push "output directory is not writable"
  let v4 := (← IO.FS.lines "/proc/net/route").toList.drop 1
  let v6 := (← IO.FS.lines "/proc/net/ipv6_route").toList.filter (!·.endsWith " lo")
  unless v4.isEmpty && v6.isEmpty do errors := errors.push "network routes are present"
  let allowed := ["LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS", "PATH", "HOME", "HOSTNAME", "PWD"]
  for entry in (String.fromUTF8! (← IO.FS.readBinFile "/proc/self/environ")).splitOn "\x00" do
    let key := (entry.splitOn "=").headD ""
    unless key.isEmpty || allowed.contains key do errors := errors.push s!"host variable leaked: {key}"
  unless exe.isEmpty do
    let run ← IO.Process.output { cmd := exe }
    if run.exitCode == 126 || run.exitCode == 127 then errors := errors.push s!"corpus binary cannot run: {run.stderr}"
  for error in errors do IO.eprintln error
  return if errors.isEmpty then 0 else 1
"""


class SandboxError(RuntimeError):
    """Isolation is unavailable, a mount was refused, or the sandbox is closed."""


class ChildError(RuntimeError):
    """The isolated process did not complete.

    ``kind`` is ``timeout`` (no new result bytes for ``timeout`` seconds), ``oom``
    (SIGKILL not sent by us, or a Lean out-of-memory report), ``crash`` (other
    signal), ``panic`` (Lean PANIC on stderr), ``exit`` (ordinary nonzero exit)
    or ``output`` (missing or malformed result).  ``results`` holds the complete
    records written before the failure.
    """

    def __init__(self, kind: str, returncode: int | None, stderr: str, results: list[dict], detail: str = ""):
        super().__init__(f"eye_corpus {kind} (returncode {returncode}) {detail}\n{stderr}".rstrip())
        self.kind = kind
        self.returncode = returncode
        self.stderr = stderr
        self.results = results


class Sandbox:
    """Select an isolation backend, prove it with a preflight, and run corpus jobs.

    ``config`` is a previously recorded ``.config``; every key in it must still
    hold, so a resumed experiment cannot silently change its isolation.
    """

    def __init__(self, root: Path, run: Path, config: dict | None = None):
        self.root = Path(root).resolve(strict=True)
        self._stages = Path(run).resolve() / "sandbox"
        self._stages.mkdir(parents=True, exist_ok=True)
        # A mount source containing any of these would expose the workspace.
        self._protected = (self.root, self.root.parent, Path.home().resolve())
        self._sysroot = Path(_output(["lean", "--print-prefix"], cwd=self.root)).resolve(strict=True)
        self._lock = threading.Lock()
        self._active: dict[str, subprocess.Popen] = {}
        self._closed = False
        self._runtime_cache: dict[tuple, list[Path]] = {}
        self._bwrap = ""
        self._image = ""
        self.config = self._select(config or {})

    def call(
        self,
        mode: str,
        module: str,
        source: bytes,
        request: dict,
        lean_path: list[Path],
        timeout: float,
        types: Path | None = None,
    ) -> list[dict]:
        """Run ``eye_corpus`` once and return its JSONL records.

        ``types`` is the host file that ``scan`` creates and ``audit`` reads.
        ``timeout`` bounds the time without growth of the result file.
        """
        if mode not in ("scan", "probe", "audit"):
            raise ValueError(f"unknown corpus mode: {mode}")
        if (types is None) != (mode == "probe"):
            raise ValueError("types is required for scan and audit, and only for them")
        exe = self.root / CORPUS_EXE
        if not exe.is_file():
            raise SandboxError(f"missing corpus binary (lake build eye_corpus): {exe}")
        search = [Path(entry) for entry in lean_path]
        if any(not entry.is_absolute() for entry in search):
            raise SandboxError("lean_path entries must be absolute")

        with self._stage() as (inp, out):
            (inp / "Source.lean").write_bytes(source)
            mounts = [(inp, WORK_IN)]
            # Lean ignores nonexistent search path entries, so they need no mount.
            mounts += [(self._source(entry), str(entry)) for entry in search if entry.exists()]
            if mode == "scan":
                request = {**request, "types": f"{WORK_OUT}/types.bin"}
            elif mode == "audit":
                mounts.append((self._source(types), WORK_TYPES))
                request = {**request, "types": WORK_TYPES}
            (inp / "request.json").write_text(
                json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False),
                encoding="utf-8",
            )
            argv = [str(exe), mode, module, f"{WORK_IN}/Source.lean", f"{WORK_IN}/request.json", f"{WORK_OUT}/result.jsonl"]
            log = out.parent / "log"
            returncode = self._execute(
                self.config["backend"], argv, mounts + self._corpus_mounts(exe), out,
                [str(entry) for entry in search], log, timeout, out / "result.jsonl",
            )
            results, problem = _records(out / "result.jsonl")
            self._classify(returncode, log, results, problem)
            if mode == "scan":
                produced = out / "types.bin"
                if not (produced.exists() and stat.S_ISREG(produced.lstat().st_mode)):
                    raise ChildError("output", returncode, _tail(log), results, "scan wrote no types file")
                partial = Path(f"{types}.partial")
                shutil.move(produced, partial)
                os.replace(partial, types)
            return results

    def close(self) -> None:
        """Kill all running jobs; later and interrupted calls raise ``SandboxError``."""
        with self._lock:
            self._closed = True
            active = list(self._active.items())
        for name, process in active:
            self._kill(name, process)

    def _select(self, wanted: dict) -> dict:
        backends = [wanted["backend"]] if "backend" in wanted else ["bwrap", "docker"]
        failures = []
        for backend in backends:
            try:
                if backend == "bwrap":
                    config = self._try_bwrap()
                elif backend == "docker":
                    config = self._try_docker(wanted.get("image"))
                else:
                    raise SandboxError("unknown backend")
            except (SandboxError, OSError, subprocess.SubprocessError) as error:
                failures.append(f"{backend}: {error}")
                continue
            changed = sorted(key for key, value in wanted.items() if config.get(key) != value)
            if changed:
                raise SandboxError(f"sandbox configuration differs from the recorded one: {', '.join(changed)}")
            return config
        raise SandboxError("no isolation backend passed the preflight; " + "; ".join(failures))

    def _try_bwrap(self) -> dict:
        # Distributions may grant user namespaces only to the system binary.
        candidates = dict.fromkeys(filter(None, (shutil.which("bwrap"), shutil.which("bwrap", path="/usr/bin"))))
        failure = "bwrap is not installed"
        for candidate in candidates:
            self._bwrap = candidate
            try:
                self._preflight("bwrap")
            except SandboxError as error:
                failure = str(error)
                continue
            return {"backend": "bwrap", "flags": list(BWRAP_FLAGS), "threads": THREADS}
        raise SandboxError(failure)

    def _try_docker(self, image: str | None) -> dict:
        self._image = image or IMAGE
        _ensure_image(self._image)
        self._preflight("docker")
        return {"backend": "docker", "flags": list(DOCKER_FLAGS), "image": self._image, "platform": PLATFORM, "threads": THREADS}

    def _preflight(self, backend: str) -> None:
        exe = self.root / CORPUS_EXE
        with self._stage() as (inp, out):
            secret = out.parent / "secret"
            secret.write_bytes(b"host only\n")
            (inp / "check.lean").write_text(SELF_TEST, encoding="utf-8")
            mounts = [(inp, WORK_IN)]
            if exe.is_file():
                mounts += self._corpus_mounts(exe, backend)
                checked = str(exe)
            else:
                mounts += self._toolchain_mounts(backend, ())
                checked = ""
            argv = [str(self._sysroot / "bin/lean"), "--run", f"{WORK_IN}/check.lean",
                    str(secret), str(self.root / "lakefile.toml"), checked]
            log = out.parent / "log"
            returncode = self._execute(backend, argv, mounts, out, [], log, 120, None)
            if returncode != 0 or not (out / "ok").is_file():
                raise SandboxError(f"preflight failed (returncode {returncode}): {_tail(log).strip()}")

    def _corpus_mounts(self, exe: Path, backend: str | None = None) -> list[tuple[Path, str]]:
        return [(exe, str(exe)), *self._toolchain_mounts(backend or self.config["backend"], (exe,))]

    def _toolchain_mounts(self, backend: str, binaries: tuple[Path, ...]) -> list[tuple[Path, str]]:
        """The toolchain plus whatever the dynamic loader needs outside it."""
        lean = self._sysroot / "bin/lean"
        key = (backend, *((path, path.stat().st_mtime_ns, path.stat().st_size) for path in binaries))
        runtime = self._runtime_cache.get(key)
        if runtime is None:
            libraries = set().union(*(_loaded_libraries(path) for path in (lean, *binaries)))
            store, files = set(), set()
            for library in libraries:
                path = Path(os.path.normpath(library))
                if path.is_relative_to(self._sysroot):
                    continue
                if path.is_relative_to("/nix/store"):
                    store.add(Path(*path.parts[:4]))
                elif backend == "bwrap":  # the container image supplies its own system libraries
                    files.add(path)
            if store and shutil.which("nix-store"):
                store = set(map(Path, _output(["nix-store", "-qR", *map(str, sorted(store))]).splitlines()))
            runtime = self._runtime_cache[key] = sorted(store | files)
        return [(self._sysroot, str(self._sysroot)), *((path, str(path)) for path in runtime)]

    def _source(self, path: Path) -> Path:
        """Resolve a caller-provided mount source, refusing ones that expose the workspace."""
        real = Path(path).resolve(strict=True)
        if any(protected.is_relative_to(real) for protected in self._protected) or (real / ".env").exists():
            raise SandboxError(f"refusing to mount {path}: it would expose the workspace or home directory")
        return real

    @contextmanager
    def _stage(self):
        stage = Path(tempfile.mkdtemp(dir=self._stages))
        try:
            inp, out = stage / "in", stage / "out"
            inp.mkdir()
            out.mkdir()
            yield inp, out
        finally:
            shutil.rmtree(stage, ignore_errors=True)

    def _execute(
        self,
        backend: str,
        argv: list[str],
        mounts: list[tuple[Path, str]],
        out: Path,
        lean_path: list[str],
        log: Path,
        timeout: float,
        progress: Path | None,
    ) -> int | None:
        """Run one isolated process; return its status, or None after a stall."""
        paths = [str(out), *(part for source, target in mounts for part in (str(source), target))]
        if any(":" in path or "," in path for path in paths):
            raise SandboxError("paths containing ':' or ',' cannot be mounted unambiguously")
        environment = {
            "HOME": "/tmp",
            "LEAN_NUM_THREADS": str(THREADS),
            "LEAN_PATH": ":".join(lean_path),
            "LEAN_SYSROOT": str(self._sysroot),
            "PATH": f"{self._sysroot}/bin:/usr/bin:/bin",
        }
        name = f"eye-{uuid.uuid4().hex}"
        if backend == "bwrap":
            command = [self._bwrap, *BWRAP_FLAGS, "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
            for source, target in mounts:
                command += ["--ro-bind", str(source), target]
            command += ["--bind", str(out), WORK_OUT]
            for key, value in environment.items():
                command += ["--setenv", key, value]
            command += ["--remount-ro", "/", "--chdir", "/tmp", "--", *argv]
        else:
            command = ["docker", "run", "--rm", "-i", "--pull", "never", "--name", name, *DOCKER_FLAGS,
                       "--user", f"{os.getuid()}:{os.getgid()}", "--workdir", "/tmp", "--entrypoint", "/bin/sh"]
            for source, target in mounts:
                command += ["--mount", f"type=bind,src={source},dst={target},readonly"]
            command += ["--mount", f"type=bind,src={out},dst={WORK_OUT}"]
            for key, value in environment.items():
                command += ["--env", f"{key}={value}"]
            command += [self._image, "-c", DOCKER_WATCH, "sh", *argv]

        with log.open("wb") as sink, self._lock:
            if self._closed:
                raise SandboxError("sandbox is closed")
            process = subprocess.Popen(
                command,
                stdin=subprocess.PIPE if backend == "docker" else subprocess.DEVNULL,
                stdout=sink,
                stderr=sink,
                start_new_session=True,
            )
            self._active[name] = process
        try:
            size, deadline = 0, time.monotonic() + timeout
            while True:
                try:
                    returncode = process.wait(0.1)
                    break
                except subprocess.TimeoutExpired:
                    pass
                current = _size(progress)
                if current != size:
                    size, deadline = current, time.monotonic() + timeout
                elif time.monotonic() > deadline:
                    returncode = None
                    break
        finally:
            if process.poll() is None:
                self._kill(name, process)
            if process.stdin:
                process.stdin.close()
            with self._lock:
                del self._active[name]
        if self._closed:
            raise SandboxError("sandbox is closed")
        if backend == "docker" and returncode in (125, 126, 127):
            raise SandboxError(f"docker could not start the job: {_tail(log).strip()}")
        return returncode

    def _kill(self, name: str, process: subprocess.Popen) -> None:
        # Killing the docker client alone would leave the container running.
        if process.args[0] == "docker":
            subprocess.run(["docker", "rm", "-f", name], capture_output=True, timeout=60, check=False)
        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        process.wait()

    def _classify(self, returncode: int | None, log: Path, results: list[dict], problem: str | None) -> None:
        with log.open("rb") as stream:
            panicked = out_of_memory = False
            for line in stream:
                panicked = panicked or PANIC.match(line) is not None
                out_of_memory = out_of_memory or b"out of memory" in line
        if returncode is None:
            kind = "timeout"
        elif returncode in (-signal.SIGKILL, 128 + signal.SIGKILL) or (returncode and out_of_memory):
            kind = "oom"
        elif returncode < 0 or returncode >= 128:
            kind = "crash"
        elif panicked:
            kind = "panic"
        elif returncode:
            kind = "exit"
        elif problem:
            kind = "output"
        else:
            return
        raise ChildError(kind, returncode, _tail(log), results, problem or "")


def _output(command: list[str], cwd: Path | None = None, timeout: float = 120) -> str:
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)
    if result.returncode:
        raise SandboxError(f"{command[0]} failed: {result.stderr.strip()}")
    return result.stdout.strip()


def _ensure_image(image: str) -> None:
    """Make the digest-pinned arm64 image available, pulling it if needed."""
    if "@sha256:" not in image:
        raise SandboxError(f"container image is not pinned by digest: {image}")
    inspect = ["docker", "image", "inspect", "--format", "{{.Architecture}}", image]
    found = subprocess.run(inspect, capture_output=True, text=True, timeout=120, check=False)
    if found.returncode:
        _output(["docker", "pull", "--quiet", "--platform", PLATFORM, image], timeout=600)
    architecture = _output(inspect)
    if architecture != "arm64":
        raise SandboxError(f"{image} is {architecture}, not {PLATFORM}")


def _loaded_libraries(binary: Path) -> set[str]:
    """The program interpreter of an ELF64 binary and every library it resolves."""
    interpreter = None
    with binary.open("rb") as stream:
        header = stream.read(64)
        if header[:6] != b"\x7fELF\x02\x01":
            raise SandboxError(f"not a little-endian ELF64 binary: {binary}")
        (offset,), (entry_size, count) = struct.unpack_from("<Q", header, 32), struct.unpack_from("<HH", header, 54)
        for index in range(count):
            stream.seek(offset + index * entry_size)
            entry = stream.read(entry_size)
            if struct.unpack_from("<I", entry)[0] == 3:  # PT_INTERP
                stream.seek(struct.unpack_from("<Q", entry, 8)[0])
                interpreter = stream.read(struct.unpack_from("<Q", entry, 32)[0]).rstrip(b"\0").decode()
                break
    if interpreter is None:
        return set()
    listed = subprocess.run([interpreter, "--list", str(binary)], env={}, capture_output=True, text=True, timeout=120, check=False)
    if listed.returncode or "not found" in listed.stdout:
        raise SandboxError(f"unresolved libraries for {binary}: {listed.stdout}{listed.stderr}")
    return {interpreter, *re.findall(r"(/\S+) \(0x", listed.stdout)}


def _size(path: Path | None) -> int:
    if path is None:
        return 0
    try:
        return path.lstat().st_size
    except FileNotFoundError:
        return 0


def _records(path: Path) -> tuple[list[dict], str | None]:
    """Parse the JSONL written by the child, never following what it created."""
    records = []
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(descriptor, "rb") as stream:
            if not stat.S_ISREG(os.fstat(descriptor).st_mode):
                return records, "result is not a regular file"
            for line in stream:
                record = json.loads(line)
                if not isinstance(record, dict):
                    return records, "result record is not an object"
                records.append(record)
    except (OSError, ValueError) as error:
        return records, f"unreadable result: {error}"
    return records, None


def _tail(log: Path, limit: int = 8192) -> str:
    with log.open("rb") as stream:
        stream.seek(max(0, stream.seek(0, os.SEEK_END) - limit))
        return stream.read().decode("utf-8", "replace")
