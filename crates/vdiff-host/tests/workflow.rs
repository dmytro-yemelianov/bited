use vdiff_host::workflow::{apply, diff, is_budget_refusal, Input, Policy, WorkflowError};
use vdiff_kernel::lifecycle::Phase;

const IDENTITY: usize = 5;
const DESTINATION: usize = 9;

const SOURCE: &[u8] = b"the quick brown fox jumps over the lazy dog";
const TARGET: &[u8] = b"the quick red fox leaps over the lazy cat";

fn patch_of(source: &[u8], target: &[u8]) -> Vec<u8> {
    let committed = diff(source, target, &Policy::standard(), IDENTITY, DESTINATION)
        .unwrap_or_else(|e| panic!("diff: {}", e.describe()));
    assert!(matches!(committed.lifecycle().phase(), Phase::Committed));
    committed.bytes().to_vec()
}

/// A patch made from the source reproduces the target, and the lifecycle commits.
#[test]
fn diff_then_apply_reproduces_the_target() {
    let patch = patch_of(SOURCE, TARGET);
    let applied = apply(SOURCE, &patch, &Policy::standard(), IDENTITY, DESTINATION)
        .unwrap_or_else(|_| panic!("apply"));
    assert_eq!(applied.bytes(), TARGET);
    assert!(matches!(applied.lifecycle().phase(), Phase::Committed));
}

#[test]
fn identical_inputs_round_trip() {
    let patch = patch_of(b"same bytes here", b"same bytes here");
    let applied = apply(
        b"same bytes here",
        &patch,
        &Policy::standard(),
        IDENTITY,
        DESTINATION,
    )
    .unwrap_or_else(|_| panic!("apply"));
    assert_eq!(applied.bytes(), b"same bytes here");
}

/// The header's source digest must match: a patch never applies to another source.
#[test]
fn apply_refuses_a_wrong_source_without_output() {
    let patch = patch_of(SOURCE, TARGET);
    // The same length, so only the source digest can refuse it.
    let mut wrong = SOURCE.to_vec();
    wrong[0] ^= 1;
    let refused = apply(&wrong, &patch, &Policy::standard(), IDENTITY, DESTINATION);
    assert!(matches!(refused, Err(WorkflowError::SourceDigest)));
}

/// A flipped payload byte fails the payload digest before any byte is applied.
#[test]
fn apply_refuses_a_corrupted_payload() {
    let mut patch = patch_of(SOURCE, TARGET);
    patch[144] ^= 1;
    assert!(matches!(
        apply(SOURCE, &patch, &Policy::standard(), IDENTITY, DESTINATION),
        Err(WorkflowError::PayloadDigest)
    ));
}

/// A wrong target digest is caught after applying: the bytes were produced, but
/// they are not the target the patch names, so nothing is committed.
#[test]
fn apply_refuses_a_wrong_target_digest() {
    let mut patch = patch_of(SOURCE, TARGET);
    patch[80] ^= 1;
    assert!(matches!(
        apply(SOURCE, &patch, &Policy::standard(), IDENTITY, DESTINATION),
        Err(WorkflowError::TargetDigest)
    ));
}

/// A header alone, or a patch cut short of its declared payload, is truncated.
#[test]
fn apply_refuses_truncated_patches() {
    let patch = patch_of(SOURCE, TARGET);
    assert!(matches!(
        apply(
            SOURCE,
            &patch[..100],
            &Policy::standard(),
            IDENTITY,
            DESTINATION
        ),
        Err(WorkflowError::Truncated)
    ));
    assert!(matches!(
        apply(
            SOURCE,
            &patch[..patch.len() - 1],
            &Policy::standard(),
            IDENTITY,
            DESTINATION
        ),
        Err(WorkflowError::Truncated)
    ));
}

/// The input limit is inclusive: exactly `max_input` bytes are accepted, one more is refused.
#[test]
fn input_limits_are_inclusive() {
    let policy = Policy {
        max_input: 8,
        ..Policy::standard()
    };
    assert!(!matches!(
        diff(&[7; 8], &[9; 8], &policy, IDENTITY, DESTINATION),
        Err(WorkflowError::TooLarge(_))
    ));
    assert!(matches!(
        diff(&[7; 9], &[9; 8], &policy, IDENTITY, DESTINATION),
        Err(WorkflowError::TooLarge(Input::Source))
    ));
    assert!(matches!(
        diff(&[7; 8], &[9; 9], &policy, IDENTITY, DESTINATION),
        Err(WorkflowError::TooLarge(Input::Target))
    ));
}

/// The reference table is refused before any work when its cells exceed the quota.
#[test]
fn cell_quota_refuses_the_table_before_work() {
    let policy = Policy {
        max_cells: 4,
        ..Policy::standard()
    };
    assert!(matches!(
        diff(b"abc", b"abd", &policy, IDENTITY, DESTINATION),
        Err(WorkflowError::Workspace(_))
    ));
}

/// A job that runs out of its ledger is refused with the budget error, not a partial output.
#[test]
fn exhausted_budget_is_a_typed_refusal() {
    // The cleanup pool holds the reference table, one cell per pair of positions, so the
    // total is that table plus two units of computation, which the diff exhausts.
    let cells = (SOURCE.len() + 1) * (TARGET.len() + 1);
    // The policy's own cleanup quota is zero, so the table alone sizes the pool.
    let policy = Policy {
        total_fuel: cells + 2,
        cleanup_fuel: 0,
        ..Policy::standard()
    };
    let refused = diff(SOURCE, TARGET, &policy, IDENTITY, DESTINATION);
    assert!(refused.as_ref().err().map_or(false, is_budget_refusal));
}

/// Empty inputs are valid: the empty-to-empty patch is only the header, and the
/// other pairs insert or delete the whole content.
#[test]
fn empty_inputs_round_trip() {
    for (source, target) in [
        (&b""[..], &b""[..]),
        (&b""[..], &b"x"[..]),
        (&b"x"[..], &b""[..]),
    ] {
        let patch = patch_of(source, target);
        let applied = apply(source, &patch, &Policy::standard(), IDENTITY, DESTINATION)
            .unwrap_or_else(|e| panic!("apply: {}", e.describe()));
        assert_eq!(applied.bytes(), target);
    }
}
