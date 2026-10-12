use vdiff_check::plan::validate;
use vdiff_contracts::plan::{PlanError, PolicyId, DP_DELETE_FIRST_V1};
use vdiff_contracts::span::{Kind, Span};

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn spans(s: &str) -> Vec<Span> {
    if s == "-" {
        return vec![];
    }
    s.split(',')
        .map(|op| {
            let (kind, len) = op.split_once(':').unwrap();
            Span {
                kind: match kind {
                    "K" => Kind::Keep,
                    "D" => Kind::Delete,
                    "I" => Kind::Insert,
                    _ => panic!("unknown fixture kind"),
                },
                len: len.parse().unwrap(),
            }
        })
        .collect()
}

fn error(e: PlanError) -> &'static str {
    match e {
        PlanError::ZeroLength => "zeroLength",
        PlanError::AdjacentKind => "adjacentKind",
        PlanError::SourceOverrun => "sourceOverrun",
        PlanError::TargetOverrun => "targetOverrun",
        PlanError::UnequalKeep => "unequalKeep",
        PlanError::SourceRemainder => "sourceRemainder",
        PlanError::TargetRemainder => "targetRemainder",
    }
}

#[test]
fn shared_fixtures_and_input_binding() {
    assert_eq!(DP_DELETE_FIRST_V1, "dp-delete-first-v1");
    for line in include_str!("../../../conformance/plan.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let row: Vec<_> = line.split('\t').collect();
        assert_eq!(row.len(), 7);
        let (source, target, ops) = (hex(row[1]), hex(row[2]), spans(row[3]));
        // The policy label must neither change validation nor grant optimality.
        for policy in [PolicyId::Unspecified, PolicyId::DpDeleteFirstV1] {
            match validate(&source, &target, &ops, policy) {
                Ok(plan) => {
                    assert_eq!(row[4], "ok", "{}", row[0]);
                    assert!(
                        std::ptr::eq(plan.source(), source.as_slice()),
                        "source binding"
                    );
                    assert!(
                        std::ptr::eq(plan.target(), target.as_slice()),
                        "target binding"
                    );
                    assert!(std::ptr::eq(plan.spans(), ops.as_slice()), "span binding");
                    assert_eq!(
                        std::mem::discriminant(&plan.policy()),
                        std::mem::discriminant(&policy),
                        "policy binding"
                    );
                }
                Err(e) => assert_eq!(error(e), row[4], "{}", row[0]),
            }
        }
    }
}

// Independent small-input oracle: expand spans into one-symbol transitions
// and consume iterators, avoiding the checker's cursor arithmetic and ranges.
fn reference(source: &[u8], target: &[u8], spans: &[Span]) -> bool {
    if spans.iter().any(|s| s.len == 0)
        || spans
            .windows(2)
            .any(|w| std::mem::discriminant(&w[0].kind) == std::mem::discriminant(&w[1].kind))
    {
        return false;
    }
    let mut source = source.iter();
    let mut target = target.iter();
    for span in spans {
        for _ in 0..span.len {
            let valid = match span.kind {
                Kind::Keep => match (source.next(), target.next()) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                },
                Kind::Delete => source.next().is_some(),
                Kind::Insert => target.next().is_some(),
            };
            if !valid {
                return false;
            }
        }
    }
    source.next().is_none() && target.next().is_none()
}

fn programs(depth: usize, prefix: &mut Vec<Span>, all: &mut Vec<Vec<Span>>) {
    all.push(prefix.clone());
    if depth == 0 {
        return;
    }
    for kind in [Kind::Keep, Kind::Delete, Kind::Insert] {
        for len in 0..3 {
            prefix.push(Span { kind, len });
            programs(depth - 1, prefix, all);
            prefix.pop();
        }
    }
}

#[test]
fn exhaustive_candidate_plans() {
    let inputs: Vec<Vec<u8>> = (0..=3)
        .flat_map(|n| (0u32..(1 << n)).map(move |m| (0..n).map(|i| (m >> i & 1) as u8).collect()))
        .collect();
    let mut candidates = vec![];
    programs(3, &mut vec![], &mut candidates);
    assert_eq!(inputs.len() * inputs.len() * candidates.len(), 184_500);
    for source in &inputs {
        for target in &inputs {
            for spans in &candidates {
                assert_eq!(
                    validate(source, target, spans, PolicyId::Unspecified).is_ok(),
                    reference(source, target, spans),
                    "{source:?} -> {target:?}"
                );
            }
        }
    }
}

/// Runs one session under the given grant prefix, then to completion. Returns the
/// total work charged and the typed result, as `validate` would report it.
fn drive_session(
    source: &[u8],
    target: &[u8],
    ops: &[Span],
    policy: PolicyId,
    grants: &[usize],
) -> (usize, Result<(), &'static str>) {
    use vdiff_check::plan::{advance, into_plan, start};
    use vdiff_contracts::plan::PlanOutcome;

    let mut session = start(source, target, ops, policy);
    let mut total = 0;
    for &grant in grants {
        let (report, next) = advance(session, grant);
        assert!(report.work_used <= grant, "work exceeds grant");
        total += report.work_used;
        session = next;
    }
    let (report, next) = advance(session, usize::MAX);
    total += report.work_used;
    assert!(
        !matches!(report.outcome, PlanOutcome::Yield),
        "terminal under any grant"
    );
    let (again, after) = advance(next, 7);
    assert_eq!(again.work_used, 0, "terminal sessions charge nothing");
    let result = match into_plan(after) {
        Some(Ok(_)) => Ok(()),
        Some(Err(e)) => Err(error(e)),
        None => panic!("completed session has no result"),
    };
    (total, result)
}

#[test]
fn session_partitions_match_validate() {
    let patterns: [&[usize]; 5] = [&[], &[1], &[2, 3], &[7], &[1; 10]];
    for line in include_str!("../../../conformance/plan.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let row: Vec<_> = line.split('\t').collect();
        let (source, target, ops) = (hex(row[1]), hex(row[2]), spans(row[3]));
        for policy in [PolicyId::Unspecified, PolicyId::DpDeleteFirstV1] {
            let expected = validate(&source, &target, &ops, policy)
                .map(|_| ())
                .map_err(error);
            let (whole_work, whole) = drive_session(&source, &target, &ops, policy, &[]);
            assert_eq!(whole, expected, "{} whole grant", row[0]);
            for grants in patterns {
                let (work, result) = drive_session(&source, &target, &ops, policy, grants);
                assert_eq!(work, whole_work, "{} work under {grants:?}", row[0]);
                assert_eq!(result, expected, "{} result under {grants:?}", row[0]);
            }
        }
    }
}
