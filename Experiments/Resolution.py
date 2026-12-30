#!/usr/bin/env python3
"""Run each unchanged Bench.lean theorem in a fresh Lean process and emit JSON.

Example: python3 Experiments/Resolution.py --baseline-lib ../baseline/.lake/build/lib/lean
The current build must already exist at .lake/build/lib/lean. No build is run.
Wall time includes Lean startup and kernel checking; heartbeats are Eye's own
reported units. Missing instrumentation is represented by null, not zero.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
# Limit matching to one theorem: a theorem body never crosses another command.
THEOREM = re.compile(r'^theorem\s+(\w+)\b(?:(?!^theorem\b|^end\b).)*?:=\s*by\s+eye[^\S\n]*$', re.M | re.S)
MODES = {
    'baseline': {},
    'engine-only': {'eye.resolution.only': 'true'},
    'engine-aux': {'eye.discovery': 'false', 'eye.library': 'false', 'eye.enum.localWeight': '0', 'eye.enum.exprWeight': '0'},
    # Keep the cut loop, but use only resolution for both conjectures and
    # the original goal. The `elim` stage has an optional solve_by_elim tail.
    'engine-discovery': {
        'eye.order.basic': '"elim"', 'eye.order.cheap': '"elim"',
        'eye.order.enhanced': '"skeleton"', 'eye.order.finish': '""',
        'eye.solveByElim': 'false', 'eye.simpAll': 'false', 'eye.simp': 'false',
        'eye.library': 'false', 'eye.enum.localWeight': '0', 'eye.enum.exprWeight': '0',
    },
    'engine-aux-discovery': {'eye.library': 'false', 'eye.enum.localWeight': '0', 'eye.enum.exprWeight': '0'},
    'default': {},
}
METRICS = ('nodes', 'unifications', 'backtracks', 'deferred', 'hits')
PROOF_INSPECTOR = r'''
open Lean Elab Command
run_cmd do
  let info ← getConstInfo `EyeBench.THEOREM_NAME
  let .thmInfo decl := info | throwError "benchmark declaration is not a theorem"
  let value := decl.value
  if value.hasSorry || value.hasMVar then throwError "benchmark proof is incomplete"
  logInfo m!"resolution-proof-size {value.sizeWithoutSharing}"
'''


def run_one(lean, source, matches, selected, mode, lib, heartbeats, timeout):
    pieces = []
    start = 0
    for match in matches:
        pieces.append(source[start:match.start()])
        if match.group(1) == selected:
            pieces.append(match.group())
        start = match.end()
    pieces.append(source[start:])
    opts = {'maxHeartbeats': str(heartbeats), 'eye.stats.json': 'true', **MODES[mode]}
    settings = ''.join(f'set_option {key} {value}\n' for key, value in opts.items())
    text = ''.join(pieces).replace('import Eye\n', 'import Eye\n' + settings, 1)
    text += PROOF_INSPECTOR.replace('THEOREM_NAME', selected)
    env = os.environ.copy()
    # Never search the current checkout when measuring the frozen baseline.
    env['LEAN_PATH'] = str(lib.resolve())
    with tempfile.TemporaryDirectory(prefix='eye-resolution-') as tmp:
        path = Path(tmp) / 'Case.lean'
        path.write_text(text, encoding='utf-8')
        start_time = time.monotonic()
        try:
            proc = subprocess.run([lean, str(path)], cwd=tmp, env=env,
                                  text=True, capture_output=True, timeout=timeout)
            elapsed = time.monotonic() - start_time
        except subprocess.TimeoutExpired as exc:
            return {'theorem': selected, 'success': False, 'status': 'process_timeout',
                    'seconds': time.monotonic() - start_time, 'heartbeats': None,
                    'proof_expr_size': None, **dict.fromkeys(METRICS),
                    'diagnostic': str(exc)}
    output = proc.stdout + '\n' + proc.stderr
    events = []
    for line in output.splitlines():
        if 'eye-json ' in line:
            try:
                events.append(json.loads(line.split('eye-json ', 1)[1]))
            except json.JSONDecodeError as exc:
                raise RuntimeError(f'invalid Eye event for {selected}: {line}') from exc
    results = [e for e in events if e.get('event') == 'result']
    resolution = [e for e in events if e.get('event') == 'resolution']
    sizes = re.findall(r'resolution-proof-size (\d+)', output)
    success = proc.returncode == 0 and len(sizes) == 1 and bool(results) and results[-1].get('status') == 'success'
    # The old implementation only exposed skeleton nodes and combined cache
    # hits. A portfolio that short-circuits before these stages did zero work
    # there. Don't treat a failed invocation of Lean as a zero-cost proof.
    metrics = dict.fromkeys(METRICS)
    if results:
        cache = [e for e in events if e.get('event') == 'cache']
        if mode == 'baseline':
            metrics['nodes'] = sum(e['nodes'] for e in cache)
            metrics['hits'] = sum(e['hits'] for e in cache)
        else:
            metrics = {key: sum(e[key] for e in resolution) for key in METRICS}
            metrics['hits'] += sum(e['hits'] for e in cache)
    return {'theorem': selected, 'success': success,
            'status': 'success' if success else (results[-1].get('status', 'error') if results and results[-1].get('status') != 'success' else 'error'),
            'seconds': elapsed, 'heartbeats': results[-1].get('heartbeats') if results else None,
            'proof_expr_size': int(sizes[0]) if success else None, **metrics,
            'diagnostic': None if success else output.strip(), 'events': events}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline-lib', type=Path, required=True, help='directory containing baseline Eye.olean')
    parser.add_argument('--current-lib', type=Path, default=ROOT / '.lake/build/lib/lean')
    parser.add_argument('--mode', choices=list(MODES), action='append', help='repeat to select modes; default all')
    parser.add_argument('--theorem', action='append', help='repeat to select theorems; default all 48')
    parser.add_argument('--heartbeats', type=int, default=200000)
    parser.add_argument('--timeout', type=float, default=120.0, help='per-process wall-clock safety limit in seconds')
    args = parser.parse_args()
    if args.heartbeats <= 0 or args.timeout <= 0:
        parser.error('heartbeats and timeout must be positive')
    source = (ROOT / 'Bench.lean').read_text(encoding='utf-8')
    matches = list(THEOREM.finditer(source))
    names = [m.group(1) for m in matches]
    if len(names) != 48 or len(set(names)) != 48:
        parser.error(f'expected 48 distinct Bench.lean theorems, found {len(names)}')
    selected = args.theorem or names
    if set(selected) - set(names):
        parser.error('unknown theorem(s): ' + ', '.join(sorted(set(selected) - set(names))))
    modes = args.mode or list(MODES)
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip()
    lean = Path(prefix) / 'bin/lean'
    output = {'lean': subprocess.check_output([lean, '--version'], text=True).strip(),
              'heartbeats_limit': args.heartbeats, 'timeout_seconds': args.timeout,
              'timing': 'wall seconds per fresh Lean process, including import and kernel checking',
              'metrics_note': 'null means unavailable; baseline counts skeleton nodes, new modes count resolution work items; hits include specialization',
              'modes': {}}
    for mode in modes:
        lib = args.baseline_lib if mode == 'baseline' else args.current_lib
        if not (lib / 'Eye.olean').is_file():
            parser.error(f'{mode}: missing {lib / "Eye.olean"}')
        rows = [run_one(lean, source, matches, name, mode, lib, args.heartbeats, args.timeout)
                for name in selected]
        totals = {key: sum(row[key] for row in rows) if all(row[key] is not None for row in rows) else None
                  for key in ('seconds', 'heartbeats', *METRICS)}
        proofs = [row['proof_expr_size'] for row in rows if row['success']]
        totals['proof_expr_size'] = sum(proofs)
        output['modes'][mode] = {'library': str(lib.resolve()), 'successes': len(proofs),
                                 'total': len(rows), 'totals': totals, 'theorems': rows}
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
