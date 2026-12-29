"""Offline tests of kimi.py: a loopback HTTPS upstream stands in for RIKYU.

Most cases use a small stand-in for the Codex CLI; RealCodexTest runs the
pinned binary when `kimi.install` has put one under .lake/mathlib-eye/tools
(or $EYE_CODEX_TOOLS). Nothing leaves the machine.
"""
import http.server
import json
import os
import shutil
import signal
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

import kimi

KEY = "test-key-never-given-to-codex"
TIMINGS = kimi.Timings(connect=5, idle=1, process=20, backoff_base=0.02, backoff_cap=0.1,
                       jitter=0.01, cooldown=0.4)

# Behaviour is chosen by markers in the prompt: KILL/HANG misbehave once, PROBE
# tries to misuse the loopback forwarder.
FAKE_CODEX = r"""
import json, os, signal, sys, time, tomllib, urllib.error, urllib.request
from pathlib import Path

prompt = sys.stdin.read()
config = tomllib.loads((Path(os.environ["CODEX_HOME"]) / "config.toml").read_text())
base = config["model_providers"]["rikyu"]["base_url"]
log = Path(__file__).with_name("codex.log")
first = not log.exists() or json.dumps(prompt) not in log.read_text()
record = {"prompt": prompt, "pid": os.getpid(), "env": dict(os.environ), "cwd": os.listdir(".")}


def post(url, token):
    body = {"model": sys.argv[sys.argv.index("--model") + 1], "stream": True,
            "messages": [{"role": "user", "content": prompt}],
            "tools": [{"type": "function", "function": {"name": "shell"}}]}
    request = urllib.request.Request(url, json.dumps(body).encode(),
                                     {"Authorization": "Bearer " + token})
    return urllib.request.urlopen(request, timeout=30)


def status(url, token):
    try:
        post(url, token).close()
        return 200
    except urllib.error.HTTPError as error:
        return error.code


def note():
    with log.open("a") as out:
        out.write(json.dumps(record) + "\n")


if first and "KILL" in prompt:
    note()
    os.kill(os.getpid(), signal.SIGKILL)
if first and "HANG" in prompt:
    note()
    time.sleep(60)
url, token = base + "/chat/completions", os.environ["EYE_JOB_TOKEN"]
if "PROBE" in prompt:
    record["probe"] = [status(url, "wrong"), status(base + "/models", token)]
try:
    stream = post(url, token).read().decode()
except Exception:
    note()
    sys.exit(1)
if "PROBE" in prompt:
    record["probe"].append(status(url, token))
record["stream"] = stream
note()
text, done = "", False
for line in stream.splitlines():
    if line == "data: [DONE]":
        done = True
    elif line.startswith("data: "):
        for choice in json.loads(line[6:]).get("choices") or []:
            text += choice["delta"].get("content") or ""
if not done:
    sys.exit(1)
Path(sys.argv[sys.argv.index("--output-last-message") + 1]).write_text(text)
"""


def setUpModule():
    global CERTIFICATES, CERT, CERT_KEY
    if not shutil.which("openssl"):
        raise unittest.SkipTest("openssl is needed for the loopback HTTPS upstream")
    CERTIFICATES = tempfile.TemporaryDirectory()
    CERT = str(Path(CERTIFICATES.name) / "cert.pem")
    CERT_KEY = str(Path(CERTIFICATES.name) / "key.pem")
    subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
                    "-subj", "/CN=127.0.0.1", "-addext", "subjectAltName=IP:127.0.0.1",
                    "-keyout", CERT_KEY, "-out", CERT], check=True, capture_output=True)


def tearDownModule():
    CERTIFICATES.cleanup()


def answer(content, finish="stop", model=kimi.MODEL):
    return ("events", [
        {"model": model, "choices": [{"index": 0, "delta": {"reasoning_content": "SECRET"}}]},
        {"model": model, "choices": [{"index": 0, "delta": {"content": content},
                                      "finish_reason": finish}]},
        {"model": model, "choices": [],
         "usage": {"prompt_tokens": 3, "completion_tokens": 2, "total_tokens": 5}},
    ])


def status(code, body="", **headers):
    return ("status", code, body, headers)


class Upstream(http.server.ThreadingHTTPServer):
    """`script[prompt]` lists the actions for successive requests of that prompt."""

    daemon_threads = True
    request_queue_size = 64

    def __init__(self):
        super().__init__(("127.0.0.1", 0), Handler)
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(CERT, CERT_KEY)
        self.socket = context.wrap_socket(self.socket, server_side=True)
        self.script, self.requests, self.delay = {}, [], 0.0
        self.active = self.peak = 0
        self.lock = threading.Lock()
        threading.Thread(target=self.serve_forever, kwargs={"poll_interval": 0.05},
                         daemon=True).start()

    def prompts(self):
        return [r["body"]["messages"][-1]["content"] for r in self.requests]

    def handle_error(self, request, client_address):
        pass


class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        server = self.server
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        with server.lock:
            server.requests.append({"path": self.path, "headers": dict(self.headers), "body": body})
            server.active += 1
            server.peak = max(server.peak, server.active)
            actions = server.script.get(body["messages"][-1]["content"].strip())
            action = actions.pop(0) if actions else answer('{"ok":true}')
        try:
            time.sleep(server.delay)
            self.respond(*action)
        finally:
            with server.lock:
                server.active -= 1

    def respond(self, kind, *args):
        if kind == "status":
            code, body, headers = args
            self.send_response(code)
            for name, value in headers.items():
                self.send_header(name.replace("_", "-"), value)
            self.end_headers()
            self.wfile.write(body.encode())
            return
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.end_headers()
        if kind == "stall":
            time.sleep(2)
            return
        events = args[0] if kind == "events" else answer("{")[1][:2]
        if kind == "cut":
            del events[1]["choices"][0]["finish_reason"]
        for event in events:
            self.wfile.write(f": keep-alive\ndata: {json.dumps(event)}\n\n".encode())
        if kind == "events":
            self.wfile.write(b"data: [DONE]\n\n")


class Fixture(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.upstream = Upstream()
        self.addCleanup(self.upstream.server_close)
        self.addCleanup(self.upstream.shutdown)
        self.base = f"https://127.0.0.1:{self.upstream.server_port}/v1"
        self.env_file = self.write_env(f"RIKYU_BASE_URL={self.base}\nRIKYU_API_KEY={KEY}\n")

    def write_env(self, text):
        path = self.root / ".env"
        path.write_text(text)
        return path

    def tools(self):
        codex = self.root / "tools/node_modules/.bin/codex"
        codex.parent.mkdir(parents=True, exist_ok=True)
        codex.write_text(f"#!{sys.executable}\n{FAKE_CODEX}")
        codex.chmod(0o755)
        return self.root / "tools"

    def client(self, tools=None, timings=TIMINGS, trust=True):
        context = ssl.create_default_context(cafile=CERT) if trust else None
        client = kimi.Client(self.env_file, tools or self.tools(), timings=timings, context=context)
        self.addCleanup(client.close)
        return client

    def codex_runs(self):
        log = self.root / "tools/node_modules/.bin/codex.log"
        return [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []

    def assert_dead(self, pid):
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)


class LoadEnvTest(Fixture):
    def test_reads_only_the_two_rikyu_values(self):
        path = self.write_env("# x\nRIVAULT_API_KEY=a\nRIVAULT_API_KEY=b\n"
                              "export RIKYU_BASE_URL='https://example.invalid/v1'\n"
                              'RIKYU_API_KEY="k$x"\n')
        self.assertEqual(kimi.load_env(path), ("https://example.invalid/v1", "k$x"))

    def test_rejects_unsafe_configuration_before_sending(self):
        url, key = "RIKYU_BASE_URL=https://h.invalid/v1\n", "RIKYU_API_KEY=k\n"
        cases = {
            "missing": url, "empty": url + "RIKYU_API_KEY=\n", "duplicate": url + key + key,
            "space": url + "RIKYU_API_KEY=a b\n",
            "http": "RIKYU_BASE_URL=http://h.invalid/v1\n" + key,
            "userinfo": "RIKYU_BASE_URL=https://u:p@h.invalid/v1\n" + key,
            "query": "RIKYU_BASE_URL=https://h.invalid/v1?a=1\n" + key,
            "port": "RIKYU_BASE_URL=https://h.invalid:x/v1\n" + key,
        }
        for name, text in cases.items():
            with self.subTest(name), self.assertRaises(kimi.Paused) as raised:
                kimi.load_env(self.write_env(text))
            self.assertNotIn("h.invalid", str(raised.exception))


class ClientTest(Fixture):
    def test_success_sends_only_the_allowed_request_from_an_isolated_child(self):
        self.upstream.script["p"] = [answer('```json\n{"items":[]}\n```')]
        [result] = self.client().wave(["p"])
        self.assertEqual(result["answer"], {"items": []})
        self.assertIsNone(result["error"])
        self.assertEqual(result["stats"]["usage"],
                         {"prompt_tokens": 3, "completion_tokens": 2, "total_tokens": 5})
        self.assertEqual((result["stats"]["sends"], result["stats"]["model"]), (1, kimi.MODEL))
        [request] = self.upstream.requests
        self.assertEqual(request["path"], "/v1/chat/completions")
        self.assertEqual(request["headers"]["Authorization"], f"Bearer {KEY}")
        self.assertEqual(set(request["body"]),
                         {"model", "messages", "stream", "store", "stream_options"})
        self.assertIs(request["body"]["store"], False)
        self.assertEqual(request["body"]["stream_options"], {"include_usage": True})
        [run] = self.codex_runs()
        self.assertEqual(run["cwd"], [])
        self.assertNotIn(KEY, json.dumps(run))
        self.assertNotIn(self.base, json.dumps(run))
        self.assertNotIn("SECRET", run["stream"])
        self.assertFalse(Path(run["env"]["HOME"]).exists())
        self.assertNotEqual(run["env"]["HOME"], os.environ.get("HOME"))

    def test_width_ramps_on_full_batches_and_never_exceeds_ten(self):
        self.upstream.delay = 0.05
        client = self.client()
        client.wave(["a", "b", "c", "d"])
        self.assertEqual(client.width, 4, "a partial batch must not widen")
        results = client.wave([str(i) for i in range(33)])
        self.assertTrue(all(r["answer"] == {"ok": True} for r in results))
        self.assertEqual([h["width"] for h in client.history], [1, 2, 4, 4, 8, 10, 10, 10])
        self.assertLessEqual(self.upstream.peak, 10)
        self.assertLessEqual(max(h["peak"] for h in client.history), 10)
        self.assertEqual(len({r["stats"]["request_id"] for r in results}), 33)

    def test_rate_limit_halves_width_and_waits_for_retry_after(self):
        client = self.client()
        client.wave(["a", "b", "c"])
        self.upstream.script["limited"] = [status(429, Retry_After="1")]
        started = time.monotonic()
        results = client.wave(["limited", "d", "e", "f"])
        self.assertGreaterEqual(time.monotonic() - started, 1)
        self.assertEqual(results[0]["answer"], {"ok": True})
        self.assertEqual((results[0]["stats"]["sends"], results[0]["stats"]["retries"]), (2, 1))
        limited = client.history[2]
        self.assertEqual((limited["width"], limited["width_after"]), (4, 2))
        self.assertEqual(limited["transport_errors"], ["http_429"])
        self.assertGreaterEqual(limited["delay"], 1)

    def test_transient_failures_are_retried(self):
        cases = {
            "server": (status(503), "http_503"),
            "truncated": (("cut",), "disconnect"),
            "silent": (("stall",), "timeout"),
            "in-stream": (("events", [{"error": {"message": "overloaded"}}]), "upstream_error"),
            "garbled": (status(200, "data: {oops\n\n", Content_Type="text/event-stream"),
                        "protocol"),
        }
        client = self.client()
        for prompt, (action, code) in cases.items():
            with self.subTest(prompt):
                self.upstream.script[prompt] = [action]
                [result] = client.wave([prompt])
                self.assertEqual(result["answer"], {"ok": True})
                self.assertEqual(result["stats"]["transport_errors"], [code])
                self.assertEqual(self.upstream.prompts().count(prompt), 2)

    def test_killed_and_hung_children_are_reaped_and_retried(self):
        timings = kimi.Timings(process=2, backoff_base=0.02, jitter=0)
        client = self.client(timings=timings)
        for prompt, code in (("KILL", "cli_killed"), ("HANG", "timeout")):
            with self.subTest(prompt):
                [result] = client.wave([prompt])
                self.assertEqual(result["answer"], {"ok": True})
                self.assertEqual(result["stats"]["transport_errors"], [code])
        for run in self.codex_runs():
            self.assert_dead(run["pid"])

    def test_five_consecutive_failures_cool_down_to_a_single_probe(self):
        client = self.client()
        client.wave(["warm"])
        self.upstream.script["p"] = [status(500)] * 5
        [result] = client.wave(["p"])
        self.assertEqual(result["stats"]["sends"], 6)
        fifth = client.history[5]
        self.assertGreaterEqual(fifth["delay"], TIMINGS.cooldown)
        self.assertEqual(fifth["width_after"], 1)
        self.assertLess(client.history[4]["delay"], TIMINGS.cooldown)

    def test_exhausted_retries_pause_and_keep_finished_answers(self):
        self.upstream.script["bad"] = [status(502)] * 10
        client = self.client()
        with self.assertRaises(kimi.Paused) as raised:
            client.wave(["good", "bad"])
        self.assertEqual(raised.exception.results[0]["answer"], {"ok": True})
        self.assertIsNone(raised.exception.results[1])
        self.assertEqual(self.upstream.prompts().count("bad"), 1 + kimi.MAX_RETRIES)
        sent = len(self.upstream.requests)
        with self.assertRaises(kimi.Paused):
            client.wave(["more"])
        self.assertEqual(len(self.upstream.requests), sent)

    def test_authentication_and_incompatibility_pause_at_once(self):
        cases = {
            "http_401": status(401), "http_403": status(403), "http_404": status(404),
            "http_400": status(400, "unsupported parameter"),
            "http_307": status(307, Location=self.base + "/elsewhere"),
            "model_mismatch": answer("{}", model="another-model"),
            "not_event_stream": status(200, "{}", Content_Type="application/json"),
        }
        for reason, action in cases.items():
            with self.subTest(reason):
                self.upstream.script[reason] = [action]
                client = self.client()
                with self.assertRaises(kimi.Paused) as raised:
                    client.wave([reason])
                self.assertEqual(raised.exception.reason, reason)
                self.assertEqual(self.upstream.prompts().count(reason), 1)
        self.assertEqual({r["path"] for r in self.upstream.requests}, {"/v1/chat/completions"})

    def test_untrusted_certificate_is_never_sent_the_key(self):
        with self.assertRaises(kimi.Paused) as raised:
            self.client(trust=False).wave(["p"])
        self.assertEqual(raised.exception.reason, "tls_verification")
        self.assertEqual(self.upstream.requests, [])

    def test_answer_level_errors_are_returned_without_retry(self):
        cases = {
            "long": (status(400, '{"error":{"code":"context_length_exceeded"}}'), "context"),
            "huge": (status(413), "context"),
            "filtered": (status(400, "content_filter"), "refused"),
            "cut-off": (answer('{"a":1}', finish="length"), "incomplete"),
            "prose": (answer("here is a proof"), "malformed"),
            "list": (answer("[]"), "malformed"),
            "nan": (answer('{"a":NaN}'), "malformed"),
            "empty": (answer(""), "malformed"),
        }
        client = self.client()
        for prompt, (action, error) in cases.items():
            with self.subTest(prompt):
                self.upstream.script[prompt] = [action]
                [result] = client.wave([prompt])
                self.assertEqual((result["answer"], result["error"]), (None, error))
                self.assertEqual(self.upstream.prompts().count(prompt), 1)

    def test_job_token_opens_exactly_one_stream(self):
        [result] = self.client().wave(["PROBE"])
        self.assertEqual(result["answer"], {"ok": True})
        self.assertEqual(self.codex_runs()[0]["probe"], [401, 404, 409])
        self.assertEqual(len(self.upstream.requests), 1)

    def test_interrupt_kills_children_and_stops_sending(self):
        client = self.client()
        client.wave(["a"])

        def interrupt():
            deadline = time.monotonic() + 10
            while time.monotonic() < deadline and len(self.codex_runs()) < 3:
                time.sleep(0.02)
            signal.pthread_kill(threading.main_thread().ident, signal.SIGINT)

        thread = threading.Thread(target=interrupt)
        thread.start()
        started = time.monotonic()
        with self.assertRaises(KeyboardInterrupt):
            client.wave(["HANG 1", "HANG 2"])
        thread.join()
        self.assertLess(time.monotonic() - started, 15)
        hung = [r for r in self.codex_runs() if r["prompt"].startswith("HANG")]
        self.assertEqual(len(hung), 2)
        for run in hung:
            self.assert_dead(run["pid"])
        with self.assertRaises(kimi.Paused):
            client.wave(["b"])


TOOLS = Path(os.environ.get("EYE_CODEX_TOOLS")
             or Path(__file__).resolve().parents[2] / ".lake/mathlib-eye/tools")


@unittest.skipUnless((TOOLS / "node_modules/.bin/codex").is_file(), "pinned codex not installed")
class RealCodexTest(Fixture):
    def test_pinned_cli_speaks_the_forwarder_protocol(self):
        self.assertEqual(kimi.install(TOOLS)["cli"], f"codex-cli {kimi.VERSION}")
        self.upstream.script["Return the object."] = [
            status(429), answer('{"items":[{"id":"x","hints":[[]]}]}')]
        [result] = self.client(tools=TOOLS).wave(["Return the object."])
        self.assertEqual(result["answer"], {"items": [{"id": "x", "hints": [[]]}]})
        self.assertEqual(result["stats"]["transport_errors"], ["http_429"])
        self.assertEqual(result["stats"]["usage"]["total_tokens"], 5)
        body = self.upstream.requests[-1]["body"]
        self.assertNotIn("tools", body)
        self.assertEqual(body["messages"][0],
                         {"role": "system", "content": kimi.INSTRUCTIONS.strip()})

    def test_pinned_cli_failures_are_classified(self):
        client = self.client(tools=TOOLS)
        for prompt, action, error in (
                ("context", status(400, "context_length_exceeded"), "context"),
                ("length", answer('{"a":', finish="length"), "incomplete"),
                ("empty", answer(""), "malformed")):
            with self.subTest(prompt):
                self.upstream.script[prompt] = [action]
                [result] = client.wave([prompt])
                self.assertEqual((result["answer"], result["error"]), (None, error))
        self.upstream.script["auth"] = [status(401)]
        with self.assertRaises(kimi.Paused):
            client.wave(["auth"])


if __name__ == "__main__":
    unittest.main()
