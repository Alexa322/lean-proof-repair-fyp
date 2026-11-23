#!/usr/bin/env python3
"""Offline integrity/provenance checks for the frozen Stage 3.3.16 five-case run.

Reads an extracted run folder OR a run ZIP. Makes no network/API/Lean calls.
Verifies recorded Lean verdict evidence, not mathematical validity itself.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
import re
import sys
from zipfile import ZipFile

RUN_ID = '20261122_032324_955683_51c9cb'
ARCHIVE_SHA256 = '982947b90ed521ad561de45f42b743748676fc6d09f2edb7ca92cedc2fe5b3be'
CASES = ['factorial', 'reverse_acc', 'maximum_acc', 'stack_push_pop', 'binary_search']
SUCCESS = {'reverse_acc', 'maximum_acc', 'stack_push_pop'}
EXPECTED_REQUESTS = {'factorial': 5, 'reverse_acc': 1, 'maximum_acc': 4,
                     'stack_push_pop': 1, 'binary_search': 3}


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path, help='Extracted run directory or archived .zip')
    parser.add_argument('--out', type=Path, default=Path('stage316_baseline_verification.json'))
    args = parser.parse_args()
    path = args.run.expanduser().resolve()
    if not path.exists():
        parser.error(f'Not found: {path}')

    zf = ZipFile(path) if path.is_file() and path.suffix.lower() == '.zip' else None
    if zf is None and not path.is_dir():
        parser.error('Argument must be a run directory or ZIP file')
    prefix = ''
    if zf:
        matches = [n for n in zf.namelist() if n.endswith('/summary.json') and
                   not n.startswith('__MACOSX/') and n.count('/') == 1]
        if len(matches) != 1:
            parser.error('Cannot identify one run root inside ZIP')
        prefix = matches[0].removesuffix('summary.json')
    else:
        if path.name != RUN_ID:
            parser.error(f'Expected the frozen run folder {RUN_ID}, got {path.name}')

    def read(rel: str) -> bytes:
        if zf:
            return zf.read(prefix + rel)
        return (path / rel).read_bytes()

    def load(rel: str):
        return json.loads(read(rel))

    checks = []
    def verify(name: str, condition: bool, info=None) -> None:
        checks.append({'check': name, 'passed': bool(condition), 'detail': info})

    try:
        summary = load('summary.json')
        manifest = load('run_manifest.json')
        ledger = load('opus_request_ledger.json')
        archive_sha = sha(path.read_bytes()) if zf else None
        if zf:
            verify('ZIP content SHA-256 matches archived experiment', archive_sha == ARCHIVE_SHA256, archive_sha)
        verify('Run identity', (prefix.rstrip('/') if zf else path.name) == RUN_ID)
        verify('Controller version', manifest.get('stage_version') == '3.3.16')
        verify('Same five requested cases', manifest.get('requested_cases') == CASES)
        verify('Original benchmark completed', summary.get('full_benchmark_comparable') is True and
               summary.get('all_five_cases_completed') is True and summary.get('run_status') == 'completed')
        verify('Budget caps unchanged', [manifest.get('per_case_termination_budget'),
               manifest.get('per_case_correctness_budget'),
               manifest.get('global_logical_request_budget')] == [3,4,35])
        verify('Recorded totals', [summary.get('theorems_verified'),
               summary.get('functions_verified'), summary.get('direct_opus_calls')] == [3,4,14])
        requests = ledger.get('requests', {})
        counts = Counter(v.get('case') for v in requests.values())
        verify('14 distinct completed logical requests', len(requests) == 14 and
               all(v.get('status') == 'complete' for v in requests.values()))
        verify('Ledger case counts', dict(counts) == EXPECTED_REQUESTS, dict(counts))
        verify('No transport retry events in ledger', all(v.get('api_attempts_started') == 1 and
               v.get('transient_failures',0) == 0 and v.get('permanent_failures',0) == 0
               for v in requests.values()))
        source_hashes = manifest.get('original_fixture_sha256', {})
        case_details = {}
        for case in CASES:
            base = f'case_runs/{case}/'
            report = load(base + 'case_report.json')
            actual_hashes = [sha(read(base + 'source_python.py')),sha(read(base + 'fixed_theorem.txt'))]
            verify(f'{case}: fixed source and theorem SHA-256', actual_hashes == source_hashes.get(case))
            expect = case in SUCCESS
            verify(f'{case}: recorded theorem verdict', report.get('theorem_verified') is expect)
            verify(f'{case}: request count', report.get('model_calls') == EXPECTED_REQUESTS[case])
            if expect:
                final_file = read(base + 'check.lean')
                independent = read(base + 'independent_final_check.lean')
                diags = load(base + 'independent_final_check_structured_diagnostics.json')
                verify(f'{case}: final and independent Lean files identical', final_file == independent)
                verify(f'{case}: zero reported final Lean errors', diags.get('issue_count') == 0)
                verify(f'{case}: no prohibited proof placeholders',
                       re.search(rb'\b(sorry|admit|axiom)\b', final_file) is None)
            case_details[case] = {
                'status': report.get('status'), 'verified': report.get('theorem_verified'),
                'termination_verified': report.get('termination_verified'),
                'calls': report.get('model_calls'), 'proof_origin': report.get('proof_origin'),
                'proof_path': report.get('proof_path_attribution',{}).get('proof_path')}
        rootcheck = read('check.lean').decode('utf-8')
        theorem_names = re.findall(r'\btheorem\s+([A-Za-z][A-Za-z_0-9]*)\b', rootcheck)
        verify('Combined Lean file contains exactly successful theorems',
               set(theorem_names) == {f'{c}_correct' for c in SUCCESS} and len(theorem_names) == 3,
               theorem_names)
        verify('No interrupted cases', not summary.get('infrastructure_interrupted_cases'))
    except (FileNotFoundError, KeyError, json.JSONDecodeError, OSError) as e:
        print(f'ERROR while reading archive: {e}', file=sys.stderr)
        return 2
    finally:
        if zf:
            zf.close()

    result = {
        'purpose': 'read-only archive integrity and recorded-verdict audit; NOT an independent Lean recompile',
        'run_id': RUN_ID, 'source_path': str(path), 'archive_sha256': archive_sha,
        'all_checks_passed': all(c['passed'] for c in checks),
        'passed': sum(c['passed'] for c in checks), 'total': len(checks),
        'case_summary': case_details, 'checks': checks}
    args.out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(f'Stage 3.3.16 frozen baseline: {result["passed"]}/{result["total"]} archive checks passed')
    for case, item in case_details.items():
        print(f'  {case:15s} {"VERIFIED" if item["verified"] else "not verified":13s}  '
              f'Opus={item["calls"]}  path={item["proof_path"]}')
    print('Saved:', args.out)
    if not result['all_checks_passed']:
        print('FAILED:', ', '.join(c['check'] for c in checks if not c['passed']),file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
