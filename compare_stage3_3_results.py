"""Read-only five-case Stage 2.1 -> 3.3 comparison with proof provenance.

Use --stage2_1 ... --stage3_3 ... to pin exact runs. A focused single-case
run or interrupted five-case run is NOT a comparable full evaluation.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXPERIMENTS = {
    'stage2_1': 'opus_only_five_stage2_1',
    'stage3': 'opus_only_five_stage3',
    'stage3_1': 'opus_only_five_stage3_1',
    'stage3_2': 'opus_only_five_stage3_2',
    'stage3_3': 'opus_only_five_stage3_3',
}
EXPECTED = {'factorial','reverse_acc','maximum_acc','stack_push_pop','binary_search'}
INTERRUPTED = {'execution_error','paused_api_error','api_permanent_error','lean_unavailable','model_budget_exhausted'}


def newest(stage, root=ROOT):
    candidates = sorted((Path(root)/'runs'/'evaluations'/EXPERIMENTS[stage]).glob('*/summary.json'))
    if stage in {'stage3_2','stage3_3'}:
        candidates = [f for f in candidates if _complete_scope(json.loads(f.read_text(encoding='utf-8')))]
    if not candidates:
        raise FileNotFoundError(f'No completed full-five {stage} summary; pass --{stage} PATH or run the benchmark')
    return candidates[-1]


def _complete_scope(summary):
    return (summary.get('run_status') == 'completed' and
            summary.get('all_five_cases_completed') is True and
            summary.get('full_benchmark_comparable') is True and
            len(summary.get('cases',[])) == 5)


def compare(summaries):
    rows=[]
    for stage, summary in summaries.items():
        cases=summary.get('cases',[])
        names=[r.get('case') for r in cases]
        if len(names)!=5 or len(set(names))!=5 or set(names)!=EXPECTED:
            raise ValueError(f'{stage}: five original cases required; do not compare focused experiments')
        errors=[r['case'] for r in cases if r.get('status') in INTERRUPTED]
        full=not errors and summary.get('run_status','completed')=='completed' and summary.get('all_five_cases_completed',True)
        transport=summary.get('api_transport') or {}
        verified=sum(bool(r.get('verified')) for r in cases)
        paths=summary.get('proof_path_counts') or {}
        rows.append({
            'stage':stage,
            'verified_theorems':verified,
            'functions_verified':sum(bool(r.get('translation_verified')) for r in cases),
            'logical_proof_requests':int(summary.get('direct_opus_calls',sum(r.get('model_calls',0) for r in cases))),
            'api_attempts_started':transport.get('api_attempts_started'),
            'outer_retry_invocations':transport.get('outer_retry_invocations'),
            'verified_proof_path_counts':{k:v for k,v in paths.items() if k!='not_verified'},
            'localized_assisted_verified':summary.get('verified_localized_assisted_theorems',
                sum(int(r.get('localized_correctness_final_verified',0)) for r in cases)),
            'pure_localized_lean_successes':sum(r.get('localized_correctness_lean_successes',0) for r in cases),
            'compiler_severity_audits':summary.get('severity_audit_files'),
            'correctness_goal_probes':summary.get('correctness_goal_probe_files'),
            'infrastructure_interrupted_cases':errors,
            'full_five_evaluation_complete':bool(full),
        })
    return {'comparison_kind':'descriptive single runs; not statistically controlled',
        'stages':rows,
        'notes':[
            'Stage 3.3 severity and trace_state probes are diagnostic only; they cannot verify a theorem.',
            'Localized-assisted means a model fragment contributed to a fully Lean-verified final proof; a subsequent deterministic cleanup may have been required.',
            'One Opus proof request may involve multiple outer API attempts; SDK-internal retries are not observable.',
            'A full-five run with infrastructure errors is flagged, not treated as a clean completed evaluation.',
            'Lean theorem verification is not a proof of Python-to-Lean semantic equivalence.',
        ]}


def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    for name in EXPERIMENTS:
        ap.add_argument('--'+name, type=Path)
    args=ap.parse_args(argv)
    paths={name:getattr(args,name) or newest(name) for name in EXPERIMENTS}
    for name,path in paths.items():
        print(name, ':', path)
    summaries={name:json.loads(path.read_text(encoding='utf-8')) for name,path in paths.items()}
    print(json.dumps(compare(summaries), indent=2, ensure_ascii=False))
    return 0

if __name__=='__main__':
    raise SystemExit(main())
