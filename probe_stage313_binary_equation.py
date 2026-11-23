#!/usr/bin/env python3
"""Stage 3.3.13 binary-search follow-up: isolated Lean-only diagnostic.

Uses the archived second termination candidate as evidence, not as an official proof.
It tests whether named-match evidence and a correctly justified list-length
relation resolve the observed Type mismatch. No Opus/API requests are made.
Neither benchmark fixtures nor MyProject/check.lean are changed.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from probe_stage313_binary_termination import (
    MATCH, MATCH_EQ, SCOPE_AND_BULLETS, SCOPE_LINE, lean_output,
)

_HLEN_RFL = (
    'have h_len : xs.length = (py_head_1 :: py_tail_2).length := rfl'
)
_HLEN_CONGRARG = (
    'have h_len : xs.length = (py_head_1 :: py_tail_2).length := '
    'congrArg List.length stage313_eq'
)
_HLEN_SIMP = (
    'have h_len : xs.length = (py_head_1 :: py_tail_2).length := '
    'by simpa only [stage313_eq]'
)
_HLEN_DIRECT_SIMPLIFICATION = 'simp [stage313_eq]'


def make_variants(source: str) -> dict[str, str]:
    """Perform narrowly checked changes; refuse unrecognized sources."""
    if source.count(MATCH) != 1:
        raise ValueError('Expected exactly one `match xs with`')
    if source.count(_HLEN_RFL) != 2:
        raise ValueError('Expected exactly two archived `h_len := rfl` assertions')
    if not SCOPE_AND_BULLETS.search(source):
        raise ValueError('Expected braced simp_wf followed by separate bullets')

    adjusted, count = SCOPE_LINE.subn(
        lambda m: m.group('indent') + 'all_goals simp_wf', source, count=1
    )
    if count != 1:
        raise ValueError('Expected exactly one target simp_wf line')
    adjusted = adjusted.replace(MATCH, MATCH_EQ, 1)
    # Isolate whether the named equality is sufficient once used correctly.
    by_congrarg = adjusted.replace(_HLEN_RFL, _HLEN_CONGRARG)
    by_simp = adjusted.replace(_HLEN_RFL, _HLEN_SIMP)
    # Third variant checks if the equality can normalize the goals directly,
    # without committing to the exact h_len assertion. Preserve omega.
    direct_pattern = _HLEN_RFL + '\n    simp [h_len]'
    n_direct = adjusted.count(direct_pattern)
    direct = adjusted.replace(direct_pattern, _HLEN_DIRECT_SIMPLIFICATION)
    if n_direct != 2:
        raise ValueError('Expected exactly two h_len/simp pairs')
    results = {
        'named_match_congrArg_length': by_congrarg,
        'named_match_simpa_equation': by_simp,
        'named_match_direct_simplification': direct,
    }
    for label, candidate in results.items():
        if candidate == source or ':= rfl' in candidate:
            raise ValueError(f'{label}: repair did not apply')
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-folder', type=Path, default=None)
    ap.add_argument('--lean-project', type=Path, default=Path('../MyProject'))
    ap.add_argument('--timeout', type=int, default=150)
    args = ap.parse_args()

    run_folder = args.run_folder
    if run_folder is None:
        root = Path('runs/evaluations/opus_only_five_stage3_3_13')
        dirs = sorted(x for x in root.iterdir() if x.is_dir()) if root.is_dir() else []
        if not dirs:
            ap.error('No Stage 3.3.13 run folder. Use --run-folder.')
        run_folder = dirs[-1]
    run_folder = run_folder.expanduser().resolve()
    source_file = run_folder / 'case_runs/binary_search/termination_check_02.lean'
    if not source_file.is_file():
        ap.error(f'Missing archived source: {source_file}')
    lean_project = args.lean_project.expanduser().resolve()
    if not ((lean_project / 'lakefile.lean').is_file() or
            (lean_project / 'lakefile.toml').is_file()):
        ap.error(f'Missing Lake project: {lean_project}')
    try:
        candidates = make_variants(source_file.read_text(encoding='utf-8'))
    except ValueError as exc:
        ap.error(str(exc))

    report = {
        'purpose': 'diagnostic only; not an Opus-authored theorem proof or a benchmark result',
        'source_file': str(source_file),
        'run_folder': str(run_folder),
        'lean_project': str(lean_project),
        'changes': {
            'shared': ['all_goals { simp_wf } -> all_goals simp_wf',
                       'match xs with -> match stage313_eq : xs with'],
            'alternatives': ['congrArg List.length stage313_eq',
                             'simpa only [stage313_eq]',
                             'simp [stage313_eq]'],
        },
        'runs': {},
    }
    print('Stage 3.3.13 named-match equation probe — NO Opus/API calls', flush=True)
    for label, candidate in candidates.items():
        print(f'\n=== {label} ===', flush=True)
        temp_source = run_folder / f'.{label}.tmp.lean'
        try:
            temp_source.write_text(candidate, encoding='utf-8')
            result = lean_output(temp_source, lean_project, args.timeout)
        finally:
            temp_source.unlink(missing_ok=True)
        report['runs'][label] = result
        print(('LEAN ACCEPTED DIAGNOSTIC VARIANT' if result['passed'] else 'NOT VERIFIED'),
              '| errors:', result['error_count'], '| return code:', result['return_code'])
        for msg in result['messages']:
            if msg.get('severity') == 'error':
                print('  line', msg['line'], '-', msg['message'].splitlines()[0][:220])
        if result.get('timed_out') or result.get('infrastructure_error'):
            print('  timeout/infrastructure error:',
                  result.get('infrastructure_error', 'timed out'))
    output = run_folder / 'stage313_binary_equation_probe_results.json'
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(f'\nSaved: {output}')
    print('All edited Lean files were temporary. No official proof was published.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
