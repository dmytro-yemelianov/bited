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

#[test]
fn apply_enforces_the_cumulative_budget_and_protects_cleanup() {
    let patch = patch_of(b"ab", b"ac");
    assert_eq!(patch.len(), 172); // KEEP, DELETE, INSERT and one literal.
                                  // 2 source + 28 payload + 2 target hash bytes; 3 hash finishes;
                                  // 2 initialized + 172 decoded + 2 copied bytes; 5 events; 1 decoder finish.
    const WORK: usize = 217;
    for available in 0..=WORK {
        let policy = Policy {
            total_fuel: available + 7,
            cleanup_fuel: 7,
            ..Policy::standard()
        };
        let result = apply(b"ab", &patch, &policy, IDENTITY, DESTINATION);
        if available < WORK {
            assert!(result.as_ref().err().map_or(false, is_budget_refusal));
        } else {
            assert_eq!(
                result.unwrap_or_else(|_| panic!("exact budget")).bytes(),
                b"ac"
            );
        }
    }
}

#[test]
fn diff_replay_uses_the_remaining_job_budget() {
    // 400 funds preparation, DP, checking, encoding and its digests for this
    // pair, but cannot also fund decoding/reapplying and comparing the patch.
    let mut policy = Policy {
        total_fuel: 400,
        cleanup_fuel: 0,
        ..Policy::standard()
    };
    let refused = diff(b"", b"x", &policy, IDENTITY, DESTINATION);
    assert!(refused.as_ref().err().map_or(false, is_budget_refusal));
    policy.total_fuel = 600;
    assert!(diff(b"", b"x", &policy, IDENTITY, DESTINATION).is_ok());
}

#[test]
fn diff_admits_the_patch_quota_before_encoding_and_accepts_equality() {
    for max_patch in [0, 143, 144, 153] {
        let policy = Policy {
            max_patch,
            // Just enough for the table's cleanup pool and diff/check work.
            // Starting encoding instead of refusing the size would exhaust it.
            total_fuel: 10,
            cleanup_fuel: 0,
            ..Policy::standard()
        };
        assert!(matches!(
            diff(b"", b"x", &policy, IDENTITY, DESTINATION),
            Err(WorkflowError::TooLarge(Input::Patch))
        ));
    }
    for (target, max_patch) in [(&b""[..], 144), (&b"x"[..], 154)] {
        let policy = Policy {
            max_patch,
            ..Policy::standard()
        };
        let patch = diff(b"", target, &policy, IDENTITY, DESTINATION)
            .unwrap_or_else(|_| panic!("inclusive patch quota"));
        assert_eq!(patch.bytes().len(), max_patch);
    }
}

#[test]
fn budgeted_apply_handles_literals_across_hash_chunk_boundaries() {
    let mut target = b"ab".to_vec();
    target.extend(vec![0xa5; 4097]);
    let patch = patch_of(b"ab", &target);
    let applied = apply(b"ab", &patch, &Policy::standard(), IDENTITY, DESTINATION)
        .unwrap_or_else(|_| panic!("large literal"));
    assert_eq!(applied.bytes(), target);
}
