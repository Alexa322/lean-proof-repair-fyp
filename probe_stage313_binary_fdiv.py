#!/usr/bin/env python3
"""Lean-only Stage 3.3.13 diagnostic: normalize Int.fdiv before arithmetic.

No Opus/API calls. Uses an archived *failed* Lean candidate as a test input;
never modifies the official benchmark, run state, or MyProject/check.lean.
This is diagnostic work, not a verified or model-authored benchmark proof.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from probe_stage313_binary_equation import make_variants
from probe_stage313_binary_termination import lean_output

F_DIV_TO_E_DIV = 'Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)'


def variants(source: str) -> dict[str, str]:
    previous = make_variants(source)
    direct = previous['named_match_direct_simplification']
    congrarg = previous['named_match_congrArg_length']
    # The archived proof contains exactly two branch-local omega calls.
    if direct.count('\n    omega\n') != 2 or congrarg.count('\n    omega\n') != 2:
        raise ValueError('Expected exactly two branch-local omega calls')
    return {
        'direct_simp_rewrite_fdiv_to_ediv': direct.replace(
            '\n    omega\n', f'\n    rw [{F_DIV_TO_E_DIV}]\n    omega\n'),
        'direct_simp_simp_fdiv_to_ediv': direct.replace(
            '\n    omega\n', f'\n    simp only [{F_DIV_TO_E_DIV}]\n    omega\n'),
        'congrArg_rewrite_fdiv_to_ediv': congrarg.replace(
            '\n    omega\n', f'\n    rw [{F_DIV_TO_E_DIV}]\n    omega\n'),
        'isolated_arithmetic_lemma_smoke_test': '''import Mathlib
-- Only tests generic length/2 arithmetic and the named Lean conversion lemma.
example (k : Nat) : 0 ≤ (Int.ofNat (k + 1)).fdiv 2 := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  omega
example (k : Nat) : (Int.ofNat (k + 1)).fdiv 2 ≤ Int.ofNat k := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  omega
''',
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-folder', type=Path, default=None)
    ap.add_argument('--lean-project', type=Path, default=Path('../MyProject'))
    ap.add_argument('--timeout', type=int, default=150)
    ap.add_argument('--list-only', action='store_true', help='Check transformations without compiling Lean')
    args = ap.parse_args()
    run = args.run_folder
    if run is None:
        root = Path('runs/evaluations/opus_only_five_stage3_3_13')
        candidates = sorted(d for d in root.iterdir() if d.is_dir()) if root.is_dir() else []
        if not candidates:
            ap.error('Stage 3.3.13 run folder unavailable; use --run-folder')
        run = candidates[-1]
    run = run.expanduser().resolve()
    source_file = run / 'case_runs/binary_search/termination_check_02.lean'
    if not source_file.is_file():
        ap.error(f'Archived Lean candidate missing: {source_file}')
    lean_project = args.lean_project.expanduser().resolve()
    if not args.list_only and not (
        (lean_project / 'lakefile.lean').exists() or (lean_project / 'lakefile.toml').exists()
    ):
        ap.error(f'Lake project missing: {lean_project}')
    try:
        cases = variants(source_file.read_text(encoding='utf8'))
    except ValueError as exc:
        ap.error(str(exc))
    print('Int.fdiv → Int.ediv normalization probe — NO Opus/API calls', flush=True)
    report = {
        'purpose': 'Lean diagnostic only; not an Opus-authored theorem or official benchmark result',
        'source_file': str(source_file),
        'lean_project': str(lean_project),
        'hypothesis': 'the unresolved omega goals arise from Int.fdiv being an opaque arithmetic atom',
        'lemma_under_test': F_DIV_TO_E_DIV,
        'runs': {},
    }
    if args.list_only:
        for name, src in cases.items():
            print(f'{name}: {len(src)} bytes')
        return 0
    for name, src in cases.items():
        print(f'\n=== {name} ===', flush=True)
        tmp = run / f'.{name}.tmp.lean'
        try:
            tmp.write_text(src, encoding='utf-8')
            result = lean_output(tmp, lean_project, args.timeout)
        finally:
            tmp.unlink(missing_ok=True)
        report['runs'][name] = result
        print(('LEAN ACCEPTED DIAGNOSTIC VARIANT' if result['passed'] else 'NOT VERIFIED'),
              '| errors:', result['error_count'], '| return code:', result['return_code'])
        for msg in result.get('messages', []):
            if msg.get('severity') == 'error':
                print('  line', msg.get('line'), '-', msg['message'].splitlines()[0][:200])
        if result.get('timed_out') or result.get('infrastructure_error'):
            print('  infrastructure:', result.get('infrastructure_error', 'timed out'))
    path = run / 'stage313_binary_fdiv_probe_results.json'
    path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print('\nSaved:', path)
    print('Temporary files removed. Benchmarks unchanged. No official proof published.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
