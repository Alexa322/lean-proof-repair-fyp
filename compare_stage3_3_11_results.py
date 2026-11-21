"""Read-only comparison of completed original-five benchmarks through Stage 3.3.11.

Focused single-case runs are deliberately omitted, not treated as 0/5.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from compare_stage3_3_results import compare as original_compare

ROOT = Path(__file__).resolve().parent
STAGES = {
    'stage2_1': 'opus_only_five_stage2_1',
    'stage3': 'opus_only_five_stage3',
    'stage3_1': 'opus_only_five_stage3_1',
    'stage3_2': 'opus_only_five_stage3_2',
    'stage3_3': 'opus_only_five_stage3_3',
    'stage3_3_1': 'opus_only_five_stage3_3_1',
    'stage3_3_2': 'opus_only_five_stage3_3_2',
    'stage3_3_3': 'opus_only_five_stage3_3_3',
    'stage3_3_4': 'opus_only_five_stage3_3_4',
    'stage3_3_5': 'opus_only_five_stage3_3_5',
    'stage3_3_6': 'opus_only_five_stage3_3_6',
    'stage3_3_7': 'opus_only_five_stage3_3_7',
    'stage3_3_8': 'opus_only_five_stage3_3_8',
    'stage3_3_9': 'opus_only_five_stage3_3_9',
    'stage3_3_10': 'opus_only_five_stage3_3_10',
    'stage3_3_11': 'opus_only_five_stage3_3_11',
}
OPTIONAL = {'stage3_3', 'stage3_3_1', 'stage3_3_2', 'stage3_3_3',
            'stage3_3_4', 'stage3_3_5', 'stage3_3_6', 'stage3_3_7', 'stage3_3_8', 'stage3_3_9', 'stage3_3_10', 'stage3_3_11'}
EXPECTED = {'factorial', 'reverse_acc', 'maximum_acc', 'stack_push_pop', 'binary_search'}


def _valid_scope(stage: str, summary: dict) -> bool:
    cases = summary.get('cases') or []
    if len(cases) != 5 or {x.get('case') for x in cases} != EXPECTED:
        return False
    if stage in OPTIONAL:
        return (summary.get('run_status') == 'completed'
                and summary.get('all_five_cases_completed') is True
                and summary.get('full_benchmark_comparable') is True)
    return True


def newest(stage: str, root: Path = ROOT) -> Path | None:
    candidates = sorted((Path(root) / 'runs' / 'evaluations' / STAGES[stage]).glob('*/summary.json'))
    for file in reversed(candidates):
        try:
            if _valid_scope(stage, json.loads(file.read_text(encoding='utf-8'))):
                return file
        except (OSError, ValueError):
            pass
    return None


def compare(summaries: dict[str, dict], omitted=()):
    for stage, data in summaries.items():
        if not _valid_scope(stage, data):
            raise ValueError(f'{stage}: a complete, comparable original-five benchmark is required')
    data = original_compare(summaries)
    for result in data['stages']:
        stage = result['stage']
        summary = summaries[stage]
        for key in (
            'goal_state_feedback_prompts', 'goal_state_feedback_facts',
            'duplicate_strategy_responses', 'induction_alignment_warnings',
            'fold_goal_classifications', 'rewrite_failure_classifications',
            'simp_timeout_classifications', 'termination_obligation_classifications',
            'repair_strategy_history_records',
            'localized_goal_state_probes', 'whole_proof_goal_state_probes',
            'goal_state_feedback_files',
            'error_aligned_probe_attempts', 'error_aligned_probe_states',
            'error_aligned_feedback_prompts', 'multi_branch_feedback_prompts',
            'max_distinct_cases_per_prompt', 'max_distinct_states_per_prompt',
            'multi_goal_feedback_prompts', 'same_case_multi_goal_feedback_prompts',
            'opus_response_history_records', 'lean_checked_strategy_records',
            'strategy_repetition_observations', 'regressed_repair_events',
            'progressing_repair_events', 'repeated_state_cycles',
            'compiler_classification_events', 'adaptive_progress_metrics',
            'goal_shape_classification_counts',
            'termination_measure_history_records',
            'termination_distinct_measure_count',
            'termination_repeated_measure_observations',
            'termination_context_diagnostic_events',
            'termination_measure_reconsideration_gate_events',
            'termination_context_diagnostic_counts',
        ):
            result[key] = summary.get(key)
    if omitted:
        data['omitted_stages'] = list(omitted)
        data['notes'].append('Stages without a completed five-case benchmark are excluded, not treated as zero success.')
    data['notes'].append(
        'Stage 3.3.11 adds exact termination-measure history and conservative measure-reconsideration gating, before/after progress fingerprints, compiler-context feedback for unavailable names, type mismatches, coercions, failed contradictions/reflexivity, and response-level history including '
        'outputs rejected before Lean, adaptive whole/local repair-scope changes after measured no-progress, '
        'and goal-shape/induction diagnostics counted from actual retained trace_state records. Similar tactic '
        'signatures are advisory only and are not automatically rejected. These are controller observations, '
        'not proof certificates; every final theorem still requires normal and independent Lean checks.'
    )
    return data


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    for stage in STAGES:
        ap.add_argument('--' + stage, type=Path)
    args = ap.parse_args(argv)
    summaries = {}
    omitted = []
    for stage in STAGES:
        path = getattr(args, stage) or newest(stage)
        if path is None:
            if stage in OPTIONAL:
                omitted.append(stage)
                print(f'{stage}: no completed full-five run; omitted (focused tests are not comparable)')
                continue
            raise FileNotFoundError(f'No completed full-five {stage} summary; pass --{stage} PATH or run benchmark')
        print(stage + ':', path)
        summaries[stage] = json.loads(path.read_text(encoding='utf-8'))
    print(json.dumps(compare(summaries, omitted), indent=2, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
