use vdiff_kernel::lifecycle::{admit, issue, issuer, step, Error, Event, Phase, State};

fn apply(state: &State, event: Event) -> Result<State, Error> {
    step(state, event)
}

fn is_phase(state: &State, expected: fn(Phase) -> bool) -> bool {
    expected(state.phase())
}

/// The commit path with a nonzero identity: seal, validate, authorize, then commit
/// once with the bound identity and destination.
#[test]
fn commit_path_binds_the_identity_and_destination() {
    let s = admit(42, 3);
    let s = apply(&s, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(s.phase(), Phase::Sealed) && s.identity() == 42);
    let s = apply(&s, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    let s = apply(&s, Event::Authorize(7)).unwrap_or_else(|_| panic!("authorize"));
    assert!(matches!(s.phase(), Phase::Authorized) && s.destination() == 7);
    assert!(matches!(
        apply(&s, Event::Commit(41, 7)),
        Err(Error::Binding)
    ));
    assert!(matches!(
        apply(&s, Event::Commit(42, 8)),
        Err(Error::Binding)
    ));
    let done = apply(&s, Event::Commit(42, 7)).unwrap_or_else(|_| panic!("commit"));
    assert!(matches!(done.phase(), Phase::Committed));
    assert!(matches!(
        apply(&done, Event::Commit(42, 7)),
        Err(Error::Duplicate)
    ));
}

/// Cancellation is allowed before authorization and cut off once it is outstanding.
#[test]
fn cancellation_is_allowed_only_before_the_authorization_is_outstanding() {
    let t = admit(1, 3);
    assert!(matches!(
        apply(&t, Event::Cancel).map(|s| s.phase()),
        Ok(Phase::Cancelled)
    ));
    let sealed = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(
        apply(&sealed, Event::Cancel).map(|s| s.phase()),
        Ok(Phase::Cancelled)
    ));
    let validated = apply(&sealed, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    assert!(matches!(
        apply(&validated, Event::Cancel).map(|s| s.phase()),
        Ok(Phase::Cancelled)
    ));
    let authorized = apply(&validated, Event::Authorize(1)).unwrap_or_else(|_| panic!("authorize"));
    assert!(matches!(
        apply(&authorized, Event::Cancel),
        Err(Error::Cutoff)
    ));
    let committed = apply(&authorized, Event::Commit(1, 1)).unwrap_or_else(|_| panic!("commit"));
    assert!(matches!(
        apply(&committed, Event::Cancel),
        Err(Error::Phase)
    ));
}

/// Final validation is separate: authorization needs a validated artifact, and a
/// rejected artifact is terminal.
#[test]
fn authorization_requires_final_validation_and_rejection_is_terminal() {
    let t = admit(1, 3);
    assert!(matches!(apply(&t, Event::Authorize(1)), Err(Error::Phase)));
    let sealed = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(
        apply(&sealed, Event::Authorize(1)),
        Err(Error::Phase)
    ));
    let rejected = apply(&sealed, Event::Validate(false)).unwrap_or_else(|_| panic!("validate"));
    assert!(is_phase(&rejected, |p| matches!(p, Phase::Rejected)));
    assert!(matches!(
        apply(&rejected, Event::Authorize(1)),
        Err(Error::Phase)
    ));
    assert!(matches!(apply(&rejected, Event::Cancel), Err(Error::Phase)));
    assert!(matches!(
        apply(&rejected, Event::Seal(3)),
        Err(Error::Phase)
    ));
    assert!(matches!(
        apply(&rejected, Event::Commit(1, 0)),
        Err(Error::Phase)
    ));
}

/// A sealed artifact must have the admitted length, and a refusal keeps the state.
#[test]
fn sealing_checks_the_admitted_length_and_refusals_keep_the_state() {
    let t = admit(9, 3);
    assert!(matches!(apply(&t, Event::Seal(4)), Err(Error::Length)));
    assert!(matches!(
        apply(&t, Event::Validate(true)),
        Err(Error::Phase)
    ));
    let s = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(apply(&s, Event::Seal(3)), Err(Error::Phase)));
    assert_eq!(s.identity(), 9);
}

/// The issuer hands out strictly increasing identities, and refuses typed once none
/// remains below its bound, without wrapping.
#[test]
fn issued_identities_are_fresh_and_exhaustion_is_typed() {
    let (a, rest) = issue(issuer(0, 2)).unwrap_or_else(|_| panic!("first"));
    let (b, rest) = issue(rest).unwrap_or_else(|_| panic!("second"));
    assert_eq!((a, b), (0, 1));
    assert!(matches!(issue(rest), Err(Error::Exhausted)));
    assert!(matches!(issue(issuer(5, 5)), Err(Error::Exhausted)));
    let (last, rest) = issue(issuer(usize::MAX - 1, usize::MAX)).unwrap_or_else(|_| panic!("top"));
    assert_eq!(last, usize::MAX - 1);
    assert!(matches!(issue(rest), Err(Error::Exhausted)));
}

/// Identities from an issuer name lifecycles that cannot commit each other's artifacts.
#[test]
fn distinct_identities_bind_distinct_lifecycles() {
    let (first, rest) = issue(issuer(0, 2)).unwrap_or_else(|_| panic!("first"));
    let (second, _) = issue(rest).unwrap_or_else(|_| panic!("second"));
    let one = admit(first, 1);
    let one = apply(&one, Event::Seal(1)).unwrap_or_else(|_| panic!("seal"));
    let one = apply(&one, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    let one = apply(&one, Event::Authorize(1)).unwrap_or_else(|_| panic!("authorize"));
    assert!(matches!(
        apply(&one, Event::Commit(second, 1)),
        Err(Error::Binding)
    ));
}
