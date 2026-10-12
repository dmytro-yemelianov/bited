use vdiff_contracts::fuel::FuelError;
use vdiff_kernel::fuel::{self, Ledger};

fn error(e: FuelError) -> &'static str {
    match e {
        FuelError::CleanupLimit => "cleanupLimit",
        FuelError::ActiveGrant => "activeGrant",
        FuelError::ZeroMinimum => "zeroMinimum",
        FuelError::Exhausted => "exhausted",
        FuelError::BelowMinimum => "belowMinimum",
        FuelError::NoGrant => "noGrant",
        FuelError::Overreported => "overreported",
    }
}

fn number(s: &str) -> usize {
    if s == "MAX" {
        usize::MAX
    } else if let Some(offset) = s.strip_prefix("MAX-") {
        usize::MAX - offset.parse::<usize>().unwrap()
    } else {
        s.parse().unwrap()
    }
}

fn view(s: &Ledger) -> (usize, usize, usize, bool, bool) {
    let s = fuel::snapshot(s);
    (s.computation, s.cleanup, s.grant, s.active, s.cleaning)
}

#[derive(Clone, Copy, Debug)]
enum Action {
    Reserve(usize, usize),
    Settle(usize),
    Cleanup,
}

fn apply(s: &mut Ledger, action: Action) -> Result<usize, &'static str> {
    match action {
        Action::Reserve(r, m) => fuel::reserve(s, r, m),
        Action::Settle(u) => fuel::settle(s, u).map(|()| 0),
        Action::Cleanup => fuel::start_cleanup(s).map(|()| 0),
    }
    .map_err(error)
}

#[test]
fn shared_fuel_traces() {
    for line in include_str!("../../../conformance/fuel.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 10);
        let initial = fuel::new_ledger(number(f[1]), number(f[2])).map_err(error);
        if f[4] == "cleanupLimit" {
            assert_eq!(initial.err(), Some("cleanupLimit"), "{}", f[0]);
            continue;
        }
        let mut s = initial.unwrap();
        if f[3] != "-" {
            let actions: Vec<_> = f[3].split(',').collect();
            let outcomes: Vec<_> = f[4].split(',').collect();
            assert_eq!(actions.len(), outcomes.len());
            for (action, expected) in actions.iter().zip(outcomes) {
                let parts: Vec<_> = action.split(':').collect();
                let a = match parts[0] {
                    "R" => Action::Reserve(number(parts[1]), number(parts[2])),
                    "S" => Action::Settle(number(parts[1])),
                    "C" => Action::Cleanup,
                    _ => panic!("unknown action"),
                };
                let expected = if let Some(n) = expected.strip_prefix("ok:") {
                    Ok(number(n))
                } else {
                    Err(expected)
                };
                let before = view(&s);
                let actual = apply(&mut s, a);
                assert_eq!(actual, expected, "{} {action}", f[0]);
                if actual.is_err() {
                    assert_eq!(view(&s), before, "{} error atomicity", f[0]);
                }
            }
        }
        assert_eq!(
            view(&s),
            (
                number(f[5]),
                number(f[6]),
                number(f[7]),
                f[8] == "true",
                f[9] == "true"
            ),
            "{}",
            f[0]
        );
    }
}

// Independent oracle tracks cumulative spending against immutable pool limits,
// using wider arithmetic, rather than mutating remaining balances.
struct Oracle {
    limits: [u128; 2],
    spent: [u128; 2],
    pending: Option<usize>,
    phase: usize,
}

impl Oracle {
    fn apply(&mut self, action: Action) -> Result<usize, &'static str> {
        match action {
            Action::Reserve(request, minimum) => {
                if self.pending.is_some() {
                    return Err("activeGrant");
                }
                if minimum == 0 {
                    return Err("zeroMinimum");
                }
                let available = self.limits[self.phase] - self.spent[self.phase];
                if request != 0 && available < minimum as u128 {
                    return Err("exhausted");
                }
                if request != 0 && request < minimum {
                    return Err("belowMinimum");
                }
                let grant = (request as u128).min(available) as usize;
                self.pending = Some(grant);
                Ok(grant)
            }
            Action::Settle(used) => {
                let reserved = self.pending.ok_or("noGrant")?;
                if used > reserved {
                    return Err("overreported");
                }
                self.spent[self.phase] += used as u128;
                self.pending = None;
                Ok(0)
            }
            Action::Cleanup => {
                if self.pending.is_some() {
                    return Err("activeGrant");
                }
                self.phase = 1;
                Ok(0)
            }
        }
    }
}

#[test]
fn cumulative_spending_oracle() {
    let actions = [
        Action::Reserve(0, 0),
        Action::Reserve(0, 1),
        Action::Reserve(1, 1),
        Action::Reserve(2, 3),
        Action::Reserve(3, 3),
        Action::Reserve(usize::MAX, 1),
        Action::Settle(0),
        Action::Settle(1),
        Action::Settle(3),
        Action::Settle(usize::MAX),
        Action::Cleanup,
    ];
    for (total, cleanup) in [
        (0, 0),
        (1, 0),
        (1, 1),
        (5, 2),
        (usize::MAX, 1),
        (usize::MAX, usize::MAX),
    ] {
        for a in actions {
            for b in actions {
                for c in actions {
                    for d in actions {
                        let mut ledger = fuel::new_ledger(total, cleanup).map_err(error).unwrap();
                        let mut oracle = Oracle {
                            limits: [(total - cleanup) as u128, cleanup as u128],
                            spent: [0, 0],
                            pending: None,
                            phase: 0,
                        };
                        for action in [a, b, c, d] {
                            assert_eq!(
                                apply(&mut ledger, action),
                                oracle.apply(action),
                                "{total} {cleanup} {a:?} {b:?} {c:?} {d:?}"
                            );
                            assert_eq!(
                                view(&ledger),
                                (
                                    (oracle.limits[0] - oracle.spent[0]) as usize,
                                    (oracle.limits[1] - oracle.spent[1]) as usize,
                                    oracle.pending.unwrap_or(0),
                                    oracle.pending.is_some(),
                                    oracle.phase == 1,
                                )
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn repeated_slices_cannot_replenish_allowance() {
    let mut s = fuel::new_ledger(10002, 2).map_err(error).unwrap();
    for remaining in (1..=10000).rev() {
        assert_eq!(apply(&mut s, Action::Reserve(usize::MAX, 1)), Ok(remaining));
        assert_eq!(apply(&mut s, Action::Settle(1)), Ok(0));
    }
    assert_eq!(apply(&mut s, Action::Reserve(1, 1)), Err("exhausted"));
    assert_eq!(apply(&mut s, Action::Cleanup), Ok(0));
    assert_eq!(apply(&mut s, Action::Reserve(3, 1)), Ok(2));
    assert_eq!(apply(&mut s, Action::Settle(2)), Ok(0));
    assert_eq!(view(&s), (0, 0, 0, false, true));
}
