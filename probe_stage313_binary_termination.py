#!/usr/bin/env python3
"""No-Opus, non-publishing Lean diagnostic for the Stage 3.3.13 binary_search run.

Compares the archived Lean candidate with two isolated source-level diagnostics:
  * unbraces the single `all_goals { simp_wf }` tactic before later bullets;
  * uses an equation-preserving named match (`match stage313_eq : xs with`).

These edited variants are NOT submitted proofs and are NOT benchmark results.
They are compiled as disposable temporary files in the existing Lake environment.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from uuid import uuid4


SCOPE_LINE = re.compile(r'(?m)^(?P<indent>[ \t]*)all_goals\s*\{\s*simp_wf\s*\}[ \t]*$')
SCOPE_AND_BULLETS = re.compile(
    r'(?m)^(?P<indent>[ \t]*)all_goals\s*\{\s*simp_wf\s*\}[ \t]*\n'
    r'(?P=indent)[ \t]*[·-]\s+'  # only if a later same-scope bullet is present
)
MATCH = 'match xs with'
MATCH_EQ = 'match stage313_eq : xs with'


def variants(lean_text: str) -> dict[str, str]:
    if lean_text.count(MATCH) != 1:
        raise ValueError('Expected exactly one `match xs with` in archived binary_search candidate')
    if not SCOPE_AND_BULLETS.search(lean_text):
        raise ValueError('No braced `all_goals { simp_wf }` immediately preceding a bullet')
    unbraced, count = SCOPE_LINE.subn(
        lambda m: m.group('indent') + 'all_goals simp_wf', lean_text, count=1)
    if count != 1 or unbraced == lean_text:
        raise ValueError('Could not isolate single braced-tactic location')
    matched = lean_text.replace(MATCH, MATCH_EQ, 1)
    both = unbraced.replace(MATCH, MATCH_EQ, 1)
    return {
        'original_archived_candidate': lean_text,
        'unbrace_tactic_only': unbraced,
        'named_match_equation_only': matched,
        'both_structural_diagnostics': both,
    }


def lean_output(path: Path, project: Path, timeout: int) -> dict:
    temp_name = f'stage313_diagnostic_{uuid4().hex[:12]}.lean'
    temporary = project / temp_name
    try:
        temporary.write_text(path.read_text(encoding='utf-8'), encoding='utf-8')
        cp = subprocess.run(['lake', 'env', 'lean', '--json', temp_name], cwd=str(project),
                            capture_output=True, text=True, timeout=timeout, check=False)
        messages = []
        nonjson = []
        for stream in (cp.stdout, cp.stderr):
            for line in stream.splitlines():
                try:
                    data = json.loads(line)
                except json.JSONDecodeError:
                    if line.strip():
                        nonjson.append(line[:500])
                    continue
                if not isinstance(data, dict):
                    continue
                pos = data.get('pos') or {}
                messages.append({
                    'severity': data.get('severity'),
                    'line': pos.get('line') if isinstance(pos, dict) else None,
                    'column': pos.get('column') if isinstance(pos, dict) else None,
                    'message': str(data.get('data') or '')[:8000],
                })
        errors = [m for m in messages if m['severity'] == 'error']
        return {'return_code': cp.returncode, 'passed': cp.returncode == 0 and not errors,
                'error_count': len(errors), 'messages': messages,
                'non_json_output': nonjson[:30]}
    except subprocess.TimeoutExpired:
        return {'return_code': None, 'passed': False, 'timed_out': True,
                'error_count': None, 'messages': [], 'non_json_output': []}
    except OSError as exc:
        return {'return_code': None, 'passed': False, 'infrastructure_error': str(exc),
                'error_count': None, 'messages': [], 'non_json_output': []}
    finally:
        temporary.unlink(missing_ok=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-folder', type=Path, default=None,
                    help='Stage 3.3.13 run folder containing case_runs/binary_search/')
    ap.add_argument('--lean-project', type=Path, default=Path('../MyProject'))
    ap.add_argument('--attempt', choices=[1, 2, 3], type=int, default=2)
    ap.add_argument('--timeout', type=int, default=150)
    args = ap.parse_args()

    run_folder = args.run_folder
    if run_folder is None:
        folder = Path('runs/evaluations/opus_only_five_stage3_3_13')
        options = sorted(x for x in folder.iterdir() if x.is_dir()) if folder.is_dir() else []
        if not options:
            ap.error('No Stage 3.3.13 run found; specify --run-folder')
        run_folder = options[-1]
    run_folder = run_folder.expanduser().resolve()
    project = args.lean_project.expanduser().resolve()
    source = run_folder / 'case_runs' / 'binary_search' / f'termination_check_{args.attempt:02d}.lean'
    if not source.is_file():
        ap.error(f'Missing archived Lean source: {source}')
    if not (project / 'lakefile.lean').exists() and not (project / 'lakefile.toml').exists():
        ap.error(f'Not a Lake project: {project} (use --lean-project /path/to/MyProject)')

    v = variants(source.read_text(encoding='utf-8'))
    report = {'purpose': 'diagnostic only; not a theorem proof, not a benchmark result',
              'run_folder': str(run_folder), 'source_file': str(source),
              'lean_project': str(project), 'attempt': args.attempt,
              'changes': {'unbrace': 'all_goals { simp_wf } -> all_goals simp_wf',
                          'match': 'match xs with -> match stage313_eq : xs with'},
              'runs': {}}
    print('Stage 3.3.13 Lean diagnostic only — NO Opus/API calls')
    for label, source_text in v.items():
        print(f'\n=== {label} ===', flush=True)
        temp_source = run_folder / f'.stage313_{label}.tmp.lean'
        try:
            temp_source.write_text(source_text, encoding='utf-8')
            r = lean_output(temp_source, project, timeout=args.timeout)
        finally:
            temp_source.unlink(missing_ok=True)
        report['runs'][label] = r
        print('PASS' if r['passed'] else 'NOT VERIFIED', '| errors:',r['error_count'],
              '| return code:', r['return_code'])
        for msg in (m for m in r['messages'] if m['severity'] == 'error'):
            print('  line', msg['line'], '-', msg['message'].splitlines()[0][:200])
        if r.get('timed_out') or r.get('infrastructure_error'):
            print('  timeout/infrastructure issue:',r.get('infrastructure_error','timed out'))
    out = run_folder / 'stage313_binary_scope_probe_results.json'
    out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(f'\nSaved: {out}')
    print('No benchmark fixture or project check.lean was modified. No proof was published.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
