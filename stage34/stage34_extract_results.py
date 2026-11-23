#!/usr/bin/env python3
"""Read-only Stage 3.4 extraction of archived Stage 3.3.16 evidence.

Does not import pipeline modules, run Lean, call Opus, or alter benchmark sources.
Only accepts the exact frozen ZIP by its SHA-256 digest.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

EXPECTED_RUN_ID = '20261122_032324_955683_51c9cb'
EXPECTED_ARCHIVE_SHA256 = '982947b90ed521ad561de45f42b743748676fc6d09f2edb7ca92cedc2fe5b3be'
CASES = ('factorial', 'reverse_acc', 'maximum_acc', 'stack_push_pop', 'binary_search')
FIELDS = ('case','function_verified','termination_verified','theorem_verified',
          'termination_opus_calls','correctness_opus_calls','total_opus_calls',
          'elapsed_case_seconds','differential_example_count','semantic_audit_warnings',
          'successful_proof_path','status')


def require(test, msg):
    if not test:
        raise ValueError(msg)


def extract(archive):
    archive = Path(archive)
    actual = hashlib.sha256(archive.read_bytes()).hexdigest()
    require(actual == EXPECTED_ARCHIVE_SHA256,
            f'Non-baseline archive SHA-256: {actual}; expected {EXPECTED_ARCHIVE_SHA256}')
    prefix = EXPECTED_RUN_ID + '/'
    with ZipFile(archive) as z:
        read = lambda name: json.loads(z.read(prefix + name))
        summary = read('summary.json')
        manifest = read('run_manifest.json')
        ledger = read('opus_request_ledger.json')
        require(summary.get('stage_version') == '3.3.16','Wrong stage version')
        require(summary.get('run_status') == 'completed' and summary.get('full_benchmark_comparable') is True,
                'Archived benchmark not marked complete and comparable')
        require(tuple(summary.get('requested_cases',[])) == CASES,'Unexpected benchmark cases/order')
        require(manifest.get('per_case_termination_budget') == 3, 'Termination budget differs')
        require(manifest.get('per_case_correctness_budget') == 4, 'Correctness budget differs')
        require(manifest.get('global_logical_request_budget') == 35, 'Global budget differs')
        require(summary.get('model') == 'claude-opus-5-5', 'Model identifier differs')
        reqs = ledger.get('requests',{})
        require(isinstance(reqs,dict) and len(reqs) == 14, 'Request ledger must have 14 entries')
        require(all(r.get('status') == 'complete' for r in reqs.values()), 'Incomplete request in ledger')
        require(all(r.get('transient_failures') == 0 and r.get('permanent_failures') == 0 for r in reqs.values()),
                'Unexpected transport failure')
        rows=[]
        for case in CASES:
            c = read(f'case_runs/{case}/case_report.json')
            require(c.get('case') == case, f'Wrong case for {case}')
            t = int(c['termination_opus_calls']); p = int(c['correctness_opus_calls'])
            require(t <= 3 and p <= 4 and t+p == c['model_calls'], f'Invalid request budget: {case}')
            d = c.get('differential_result') or {}
            path = c.get('proof_path_attribution') or {}
            if c.get('theorem_verified'):
                diag = read(f'case_runs/{case}/independent_final_check_structured_diagnostics.json')
                require(diag.get('issue_count') == 0 and diag.get('status') == 'no_reported_errors',
                        f'Final diagnostic not clean: {case}')
                for filename in ['check.lean', 'independent_final_check.lean']:
                    require(z.read(prefix+f'case_runs/{case}/{filename}') is not None,
                            f'Missing proof evidence: {case}/{filename}')
            rows.append({
                'case':case,
                'function_verified':bool(c['translation_verified']),
                'termination_verified':bool(c['termination_verified']),
                'theorem_verified':bool(c['theorem_verified']),
                'termination_opus_calls':t,
                'correctness_opus_calls':p,
                'total_opus_calls':t+p,
                'elapsed_case_seconds':float(c['elapsed_seconds']),
                'differential_example_count':d.get('count',0),
                'semantic_audit_warnings':int(c['semantic_audit']['issue_count']),
                'successful_proof_path':path.get('proof_path','not_verified'),
                'status':c['status'],
            })
        require(sum(r['total_opus_calls'] for r in rows) == 14,'Call total not 14')
        require(sum(r['function_verified'] for r in rows) == 4,'Function count not 4')
        require(sum(r['theorem_verified'] for r in rows) == 3,'Theorem count not 3')
        require(sum(r['differential_example_count'] for r in rows) == 14, 'Differential example count differs')
        require(sum(r['semantic_audit_warnings'] for r in rows) == 7, 'Audit warning count differs')
        require(sum(r['theorem_verified'] and r['successful_proof_path']=='opus_whole_only' for r in rows)==2,
                'Direct proof count not 2')
        require(sum(r['theorem_verified'] and r['successful_proof_path']=='opus_whole_plus_deterministic_cleanup'
                    for r in rows)==1, 'Cleanup-assisted proof count not 1')
        metrics = {
            'source_experiment_id':EXPECTED_RUN_ID,
            'archive_sha256':actual,
            'stage_version':'3.3.16',
            'source_type':'original recorded evidence; no new Lean verification',
            'case_count':len(rows),
            'function_verified':sum(r['function_verified'] for r in rows),
            'theorem_verified':sum(r['theorem_verified'] for r in rows),
            'theorem_verification_rate':3/5,
            'total_logical_opus_calls':sum(r['total_opus_calls'] for r in rows),
            'global_budget':35,
            'recorded_transport_retries':0,
            'direct_model_proof_successes':2,
            'cleanup_assisted_proof_successes':1,
            'observed_differential_examples':sum(r['differential_example_count'] for r in rows),
            'semantic_audit_warning_count':sum(r['semantic_audit_warnings'] for r in rows),
            'sum_reported_case_elapsed_seconds':round(sum(r['elapsed_case_seconds'] for r in rows),2),
            'limitations':['one five-case run','no fresh Lean rerun','no formal Python/Lean semantic equivalence proof',
                           'no causal comparison of repair methods'],
        }
        return rows, metrics


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archive',type=Path,help='Original Stage 3.3.16 five-case ZIP')
    ap.add_argument('--outdir',type=Path,default=Path(__file__).resolve().parent)
    a=ap.parse_args()
    rows,metrics=extract(a.archive)
    a.outdir.mkdir(parents=True,exist_ok=True)
    csvfile=a.outdir/'STAGE3_4_CASE_METRICS.csv'
    with csvfile.open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=FIELDS); w.writeheader(); w.writerows(rows)
    (a.outdir/'STAGE3_4_SUMMARY.json').write_text(json.dumps(metrics,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    print('Stage 3.4 offline source extraction: PASS')
    print('Archive SHA-256:',metrics['archive_sha256'])
    print('Functions:',metrics['function_verified'],'/5; theorems:',metrics['theorem_verified'],'/5')
    print('Opus logical calls:',metrics['total_logical_opus_calls'],'/35')
    print('Outputs:',csvfile, a.outdir/'STAGE3_4_SUMMARY.json')
    print('No Lean or model requests were made.')


if __name__=='__main__':
    main()
