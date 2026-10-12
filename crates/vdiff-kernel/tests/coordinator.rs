use vdiff_contracts::coordinator::{CoordinatorError, JobRef, Phase};
use vdiff_contracts::fuel::FuelError;
use vdiff_kernel::coordinator::{self, Coordinator};

fn job() -> JobRef {
    JobRef {
        job: 7,
        request: 3,
        generation: 1,
    }
}

fn stranger() -> JobRef {
    JobRef {
        job: 7,
        request: 3,
        generation: 2,
    }
}

fn error(e: CoordinatorError) -> &'static str {
    match e {
        CoordinatorError::CleanupLimit => "cleanupLimit",
        CoordinatorError::Correlation => "correlation",
        CoordinatorError::Terminal => "terminal",
        CoordinatorError::Phase => "phase",
        CoordinatorError::Fuel(e) => match e {
            FuelError::CleanupLimit => "fuel.cleanupLimit",
            FuelError::ActiveGrant => "fuel.activeGrant",
            FuelError::ZeroMinimum => "fuel.zeroMinimum",
            FuelError::Exhausted => "fuel.exhausted",
            FuelError::BelowMinimum => "fuel.belowMinimum",
            FuelError::NoGrant => "fuel.noGrant",
            FuelError::Overreported => "fuel.overreported",
        },
    }
}

fn phase(p: Phase) -> &'static str {
    match p {
        Phase::Preparing => "preparing",
        Phase::Diffing => "diffing",
        Phase::Checking => "checking",
        Phase::Encoding => "encoding",
        Phase::Cleaning => "cleaning",
        Phase::Done => "done",
        Phase::Failed => "failed",
    }
}

fn view(c: &Coordinator) -> (&'static str, usize, usize, usize, bool, bool) {
    let s = coordinator::snapshot(c);
    (
        phase(s.phase),
        s.fuel.computation,
        s.fuel.cleanup,
        s.fuel.grant,
        s.fuel.active,
        s.fuel.cleaning,
    )
}

#[derive(Clone, Copy, Debug)]
enum Action {
    Reserve(usize, usize),
    Settle(usize),
    EnterDiffing,
    EnterChecking,
    EnterEncoding,
    Cleanup,
    Fail,
    Finish,
}

fn apply_as(c: &mut Coordinator, who: JobRef, action: Action) -> Result<usize, &'static str> {
    match action {
        Action::Reserve(r, m) => coordinator::reserve(c, who, r, m),
        Action::Settle(u) => coordinator::settle(c, who, u).map(|()| 0),
        Action::EnterDiffing => coordinator::enter_diffing(c, who).map(|()| 0),
        Action::EnterChecking => coordinator::enter_checking(c, who).map(|()| 0),
        Action::EnterEncoding => coordinator::enter_encoding(c, who).map(|()| 0),
        Action::Cleanup => coordinator::start_cleanup(c, who).map(|()| 0),
        Action::Fail => coordinator::fail(c, who).map(|()| 0),
        Action::Finish => coordinator::finish(c, who).map(|()| 0),
    }
    .map_err(error)
}

fn apply(c: &mut Coordinator, action: Action) -> Result<usize, &'static str> {
    apply_as(c, job(), action)
}

fn number(s: &str) -> usize {
    s.parse().unwrap_or_else(|_| panic!("not a number: {s}"))
}

/// A leading `w` submits the action as the stranger job, as in the TSV.
fn parse(token: &str) -> (JobRef, Action) {
    let (who, body) = match token.strip_prefix('w') {
        Some(rest) => (stranger(), rest),
        None => (job(), token),
    };
    let parts: Vec<_> = body.split(':').collect();
    let action = match parts[0] {
        "R" => Action::Reserve(number(parts[1]), number(parts[2])),
        "S" => Action::Settle(number(parts[1])),
        "D" => Action::EnterDiffing,
        "K" => Action::EnterChecking,
        "E" => Action::EnterEncoding,
        "C" => Action::Cleanup,
        "F" => Action::Fail,
        "X" => Action::Finish,
        other => panic!("unknown action {other}"),
    };
    (who, action)
}

fn run_scenario(
    name: &str,
    total: usize,
    cleanup: usize,
    actions: &[Action],
    outcomes: &[&str],
    final_view: (&'static str, usize, usize, usize, bool, bool),
) {
    let mut c = coordinator::admit(job(), total, cleanup)
        .unwrap_or_else(|e| panic!("{name}: admit {}", error(e)));
    assert_eq!(
        view(&c),
        ("preparing", total - cleanup, cleanup, 0, false, false),
        "{name}"
    );
    assert_eq!(actions.len(), outcomes.len(), "{name}");
    for (action, expected) in actions.iter().zip(outcomes) {
        let before = view(&c);
        let actual = apply(&mut c, *action);
        let expected = if let Some(n) = expected.strip_prefix("ok:") {
            Ok(n.parse::<usize>().unwrap())
        } else {
            Err(*expected)
        };
        assert_eq!(actual, expected, "{name} {action:?}");
        if actual.is_err() {
            assert_eq!(view(&c), before, "{name} error atomicity {action:?}");
        }
    }
    assert_eq!(view(&c), final_view, "{name}");
}

#[test]
fn admission_binds_job_split_and_phase() {
    let c = coordinator::admit(job(), 9, 4).unwrap_or_else(|_| panic!("admit"));
    let s = coordinator::snapshot(&c);
    assert_eq!((s.job.job, s.job.request, s.job.generation), (7, 3, 1));
    assert_eq!(view(&c), ("preparing", 5, 4, 0, false, false));
    assert!(matches!(
        coordinator::admit(job(), 2, 3),
        Err(CoordinatorError::CleanupLimit)
    ));
}

#[test]
fn correlation_mismatch_preserves_the_entire_coordinator() {
    let actions = [
        Action::Reserve(1, 1),
        Action::Settle(0),
        Action::EnterDiffing,
        Action::EnterChecking,
        Action::EnterEncoding,
        Action::Cleanup,
        Action::Fail,
        Action::Finish,
    ];
    for action in actions {
        let mut c = coordinator::admit(job(), 9, 4).unwrap_or_else(|_| panic!("admit"));
        // Drive into a nontrivial state first.
        assert_eq!(apply(&mut c, Action::Reserve(2, 1)), Ok(2));
        let before = view(&c);
        assert_eq!(
            apply_as(&mut c, stranger(), action),
            Err("correlation"),
            "{action:?}"
        );
        assert_eq!(view(&c), before, "{action:?}");
    }
}

#[test]
fn phase_order_is_fixed() {
    run_scenario(
        "phase-order",
        20,
        2,
        &[
            Action::EnterChecking,
            Action::EnterEncoding,
            Action::Finish,
            Action::EnterDiffing,
            Action::EnterDiffing,
            Action::EnterEncoding,
            Action::EnterChecking,
            Action::EnterChecking,
            Action::EnterEncoding,
            Action::EnterEncoding,
        ],
        &[
            "phase", "phase", "phase", "ok:0", "phase", "phase", "ok:0", "phase", "ok:0", "phase",
        ],
        ("encoding", 18, 2, 0, false, false),
    );
}

#[test]
fn reservation_blocks_phase_change_and_dispatch() {
    run_scenario(
        "blocked",
        20,
        2,
        &[
            Action::Reserve(3, 1),
            Action::EnterDiffing,
            Action::Reserve(1, 1),
            Action::Cleanup,
            Action::Fail,
            Action::Finish,
            Action::Settle(2),
            Action::EnterDiffing,
            Action::Settle(0),
        ],
        &[
            "ok:3",
            "fuel.activeGrant",
            "fuel.activeGrant",
            "fuel.activeGrant",
            "fuel.activeGrant",
            "phase",
            "ok:0",
            "ok:0",
            "fuel.noGrant",
        ],
        ("diffing", 16, 2, 0, false, false),
    );
}

#[test]
fn cleanup_is_reachable_from_every_phase_and_from_failure() {
    run_scenario(
        "cleanup-preparing",
        9,
        4,
        &[
            Action::Cleanup,
            Action::Reserve(2, 1),
            Action::Settle(1),
            Action::Finish,
            Action::Reserve(1, 1),
            Action::Cleanup,
            Action::Fail,
            Action::Finish,
        ],
        &[
            "ok:0", "ok:2", "ok:0", "ok:0", "terminal", "terminal", "phase", "phase",
        ],
        ("done", 5, 3, 0, false, true),
    );
    run_scenario(
        "cleanup-diffing",
        9,
        4,
        &[Action::EnterDiffing, Action::Cleanup, Action::Finish],
        &["ok:0", "ok:0", "ok:0"],
        ("done", 5, 4, 0, false, true),
    );
    run_scenario(
        "cleanup-checking",
        9,
        4,
        &[
            Action::EnterDiffing,
            Action::EnterChecking,
            Action::Cleanup,
            Action::Finish,
        ],
        &["ok:0", "ok:0", "ok:0", "ok:0"],
        ("done", 5, 4, 0, false, true),
    );
    run_scenario(
        "cleanup-encoding",
        9,
        4,
        &[
            Action::EnterDiffing,
            Action::EnterChecking,
            Action::EnterEncoding,
            Action::Cleanup,
            Action::Finish,
        ],
        &["ok:0", "ok:0", "ok:0", "ok:0", "ok:0"],
        ("done", 5, 4, 0, false, true),
    );
    run_scenario(
        "cleanup-failed",
        9,
        4,
        &[
            Action::Fail,
            Action::Reserve(1, 1),
            Action::Fail,
            Action::Cleanup,
            Action::Finish,
        ],
        &["ok:0", "terminal", "ok:0", "ok:0", "ok:0"],
        ("done", 5, 4, 0, false, true),
    );
}

#[test]
fn zero_grants_and_repeated_terminal_calls() {
    run_scenario(
        "zero-and-terminal",
        6,
        2,
        &[
            Action::Reserve(0, 1),
            Action::Settle(0),
            Action::Reserve(0, 1),
            Action::Settle(0),
            Action::Cleanup,
            Action::Reserve(0, 1),
            Action::Settle(0),
            Action::Finish,
            Action::Reserve(1, 1),
            Action::Settle(0),
            Action::EnterDiffing,
            Action::Cleanup,
            Action::Fail,
            Action::Finish,
        ],
        &[
            "ok:0",
            "ok:0",
            "ok:0",
            "ok:0",
            "ok:0",
            "ok:0",
            "ok:0",
            "ok:0",
            "terminal",
            "fuel.noGrant",
            "phase",
            "terminal",
            "phase",
            "phase",
        ],
        ("done", 4, 2, 0, false, true),
    );
}

#[test]
fn ledger_errors_are_typed_and_atomic() {
    run_scenario(
        "fuel-errors",
        6,
        2,
        &[
            Action::Reserve(1, 0),
            Action::Reserve(1, 2),
            Action::Reserve(1, 5),
            Action::Reserve(2, 1),
            Action::Settle(3),
            Action::Settle(1),
            Action::Settle(0),
        ],
        &[
            "fuel.zeroMinimum",
            "fuel.belowMinimum",
            "fuel.exhausted",
            "ok:2",
            "fuel.overreported",
            "ok:0",
            "fuel.noGrant",
        ],
        ("preparing", 3, 2, 0, false, false),
    );
}

// Independent oracle tracks the phase machine and cumulative spending against
// immutable pool limits, using wider arithmetic, rather than mutating the
// coordinator under test.
#[derive(Clone, Copy, PartialEq, Debug)]
enum OPhase {
    Preparing,
    Diffing,
    Checking,
    Encoding,
    Cleaning,
    Done,
    Failed,
}

struct Oracle {
    phase: OPhase,
    computation: u128,
    cleanup: u128,
    grant: Option<usize>,
    cleaning: bool,
}

impl Oracle {
    fn new(total: usize, cleanup: usize) -> Self {
        Oracle {
            phase: OPhase::Preparing,
            computation: (total - cleanup) as u128,
            cleanup: cleanup as u128,
            grant: None,
            cleaning: false,
        }
    }

    fn terminal(&self) -> bool {
        matches!(self.phase, OPhase::Done | OPhase::Failed)
    }

    fn enter(&mut self, prev: OPhase, dst: OPhase) -> Result<usize, &'static str> {
        if self.phase != prev {
            return Err("phase");
        }
        if self.grant.is_some() {
            return Err("fuel.activeGrant");
        }
        self.phase = dst;
        Ok(0)
    }

    fn apply(&mut self, action: Action) -> Result<usize, &'static str> {
        match action {
            Action::Reserve(r, m) => {
                if self.terminal() {
                    return Err("terminal");
                }
                if self.grant.is_some() {
                    return Err("fuel.activeGrant");
                }
                if m == 0 {
                    return Err("fuel.zeroMinimum");
                }
                if r == 0 {
                    self.grant = Some(0);
                    return Ok(0);
                }
                let available = if self.cleaning {
                    self.cleanup
                } else {
                    self.computation
                };
                if available < m as u128 {
                    return Err("fuel.exhausted");
                }
                if r < m {
                    return Err("fuel.belowMinimum");
                }
                let grant = (r as u128).min(available) as usize;
                self.grant = Some(grant);
                Ok(grant)
            }
            Action::Settle(u) => {
                let reserved = self.grant.ok_or("fuel.noGrant")?;
                if u > reserved {
                    return Err("fuel.overreported");
                }
                if self.cleaning {
                    self.cleanup -= u as u128;
                } else {
                    self.computation -= u as u128;
                }
                self.grant = None;
                Ok(0)
            }
            Action::EnterDiffing => self.enter(OPhase::Preparing, OPhase::Diffing),
            Action::EnterChecking => self.enter(OPhase::Diffing, OPhase::Checking),
            Action::EnterEncoding => self.enter(OPhase::Checking, OPhase::Encoding),
            Action::Cleanup => {
                if self.phase == OPhase::Done {
                    return Err("terminal");
                }
                if self.grant.is_some() {
                    return Err("fuel.activeGrant");
                }
                self.cleaning = true;
                self.phase = OPhase::Cleaning;
                Ok(0)
            }
            Action::Fail => {
                if !matches!(
                    self.phase,
                    OPhase::Preparing
                        | OPhase::Diffing
                        | OPhase::Checking
                        | OPhase::Encoding
                        | OPhase::Failed
                ) {
                    return Err("phase");
                }
                if self.grant.is_some() {
                    return Err("fuel.activeGrant");
                }
                self.phase = OPhase::Failed;
                Ok(0)
            }
            Action::Finish => {
                if self.phase != OPhase::Cleaning {
                    return Err("phase");
                }
                if self.grant.is_some() {
                    return Err("fuel.activeGrant");
                }
                self.phase = OPhase::Done;
                Ok(0)
            }
        }
    }

    fn view(&self) -> (&'static str, usize, usize, usize, bool, bool) {
        let phase = match self.phase {
            OPhase::Preparing => "preparing",
            OPhase::Diffing => "diffing",
            OPhase::Checking => "checking",
            OPhase::Encoding => "encoding",
            OPhase::Cleaning => "cleaning",
            OPhase::Done => "done",
            OPhase::Failed => "failed",
        };
        (
            phase,
            self.computation as usize,
            self.cleanup as usize,
            self.grant.unwrap_or(0),
            self.grant.is_some(),
            self.cleaning,
        )
    }
}

#[test]
fn independent_oracle_agrees_on_every_short_trace() {
    let actions = [
        Action::Reserve(0, 1),
        Action::Reserve(1, 1),
        Action::Reserve(2, 3),
        Action::Reserve(3, 3),
        Action::Settle(0),
        Action::Settle(1),
        Action::Settle(3),
        Action::EnterDiffing,
        Action::EnterChecking,
        Action::EnterEncoding,
        Action::Cleanup,
        Action::Fail,
        Action::Finish,
    ];
    for (total, cleanup) in [(0, 0), (1, 0), (1, 1), (5, 2), (9, 4)] {
        for a in actions {
            for b in actions {
                for c in actions {
                    for d in actions {
                        let mut coordinator = coordinator::admit(job(), total, cleanup)
                            .unwrap_or_else(|_| panic!("admit"));
                        let mut oracle = Oracle::new(total, cleanup);
                        for action in [a, b, c, d] {
                            assert_eq!(
                                apply(&mut coordinator, action),
                                oracle.apply(action),
                                "{total} {cleanup} {a:?} {b:?} {c:?} {d:?}"
                            );
                            assert_eq!(
                                view(&coordinator),
                                oracle.view(),
                                "{total} {cleanup} {a:?} {b:?} {c:?} {d:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn repeated_slices_cannot_replenish_allowance_across_phases() {
    let mut c = coordinator::admit(job(), 10002, 2).unwrap_or_else(|_| panic!("admit"));
    for remaining in (1..=10000).rev() {
        assert_eq!(apply(&mut c, Action::Reserve(usize::MAX, 1)), Ok(remaining));
        assert_eq!(apply(&mut c, Action::Settle(1)), Ok(0));
    }
    assert_eq!(apply(&mut c, Action::Reserve(1, 1)), Err("fuel.exhausted"));
    // Phase transitions still work; the cleanup pool is untouched until selected.
    assert_eq!(apply(&mut c, Action::EnterDiffing), Ok(0));
    assert_eq!(apply(&mut c, Action::Cleanup), Ok(0));
    assert_eq!(apply(&mut c, Action::Reserve(3, 1)), Ok(2));
    assert_eq!(apply(&mut c, Action::Settle(2)), Ok(0));
    assert_eq!(view(&c), ("cleaning", 0, 0, 0, false, true));
}

/// The same transition traces that `formal/VerifiedDiff/CoordinatorFixtures.lean`
/// checks against the Lean specification and extracted refinements.
#[test]
fn shared_coordinator_traces() {
    for line in include_str!("../../../conformance/coordinator.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 11, "{line}");
        let name = f[0];
        let (total, cleanup) = (number(f[1]), number(f[2]));
        if f[4] == "cleanupLimit" {
            let rejected = coordinator::admit(job(), total, cleanup);
            assert_eq!(rejected.err().map(error), Some("cleanupLimit"), "{name}");
            continue;
        }
        let mut c = coordinator::admit(job(), total, cleanup)
            .unwrap_or_else(|e| panic!("{name}: admit {}", error(e)));
        if f[3] != "-" {
            let actions: Vec<_> = f[3].split(',').collect();
            let outcomes: Vec<_> = f[4].split(',').collect();
            assert_eq!(actions.len(), outcomes.len(), "{name}");
            for (token, expected) in actions.iter().zip(outcomes) {
                let (who, action) = parse(token);
                let before = view(&c);
                let actual = apply_as(&mut c, who, action);
                let expected = match expected.strip_prefix("ok") {
                    Some("") => Ok(0),
                    Some(rest) => Ok(number(&rest[1..])),
                    None => Err(expected),
                };
                assert_eq!(actual, expected, "{name} {token}");
                if actual.is_err() {
                    assert_eq!(view(&c), before, "{name} error atomicity {token}");
                }
            }
        }
        let expected = (
            f[5],
            number(f[6]),
            number(f[7]),
            number(f[8]),
            f[9] == "true",
            f[10] == "true",
        );
        assert_eq!(view(&c), expected, "{name}");
    }
}
