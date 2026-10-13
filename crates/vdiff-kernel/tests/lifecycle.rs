use vdiff_kernel::lifecycle::{admit, step, Error, Event, Phase, State};

fn apply(state: &State, event: Event) -> Result<State, Error> {
    step(state, event)
}

fn is(state: &State, phase: fn(&Phase) -> bool) -> bool {
    phase(&state.phase)
}

fn tentative(expected: usize, last: usize) -> State {
    admit(expected, last)
}

/// The full path: seal, validate, authorize, then commit once with the bound
/// artifact and destination.
#[test]
fn commit_path_binds_the_sealed_artifact_and_destination() {
    let s = tentative(3, 10);
    let s = apply(&s, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(s.phase, Phase::Sealed) && s.artifact == 0 && s.next == 1);
    let s = apply(&s, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    let s = apply(&s, Event::Authorize(7)).unwrap_or_else(|_| panic!("authorize"));
    assert!(matches!(s.phase, Phase::Authorized) && s.destination == 7);
    assert!(matches!(
        apply(&s, Event::Commit(1, 7)),
        Err(Error::Binding)
    ));
    assert!(matches!(
        apply(&s, Event::Commit(0, 8)),
        Err(Error::Binding)
    ));
    let done = apply(&s, Event::Commit(0, 7)).unwrap_or_else(|_| panic!("commit"));
    assert!(matches!(done.phase, Phase::Committed));
    assert!(matches!(
        apply(&done, Event::Commit(0, 7)),
        Err(Error::Duplicate)
    ));
}

/// Cancellation is allowed before authorization and cut off once it is outstanding.
#[test]
fn cancellation_is_allowed_only_before_the_authorization_is_outstanding() {
    let t = tentative(3, 10);
    assert!(matches!(
        apply(&t, Event::Cancel).map(|s| s.phase),
        Ok(Phase::Cancelled)
    ));
    let sealed = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(
        apply(&sealed, Event::Cancel).map(|s| s.phase),
        Ok(Phase::Cancelled)
    ));
    let validated = apply(&sealed, Event::Validate(true)).unwrap_or_else(|_| panic!("validate"));
    assert!(matches!(
        apply(&validated, Event::Cancel).map(|s| s.phase),
        Ok(Phase::Cancelled)
    ));
    let authorized = apply(&validated, Event::Authorize(1)).unwrap_or_else(|_| panic!("authorize"));
    assert!(matches!(
        apply(&authorized, Event::Cancel),
        Err(Error::Cutoff)
    ));
    let committed = apply(&authorized, Event::Commit(0, 1)).unwrap_or_else(|_| panic!("commit"));
    assert!(matches!(
        apply(&committed, Event::Cancel),
        Err(Error::Phase)
    ));
}

/// Final validation is separate: authorization needs a validated artifact, and a
/// rejected artifact is terminal.
#[test]
fn authorization_requires_final_validation_and_rejection_is_terminal() {
    let t = tentative(3, 10);
    assert!(matches!(apply(&t, Event::Authorize(1)), Err(Error::Phase)));
    let sealed = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(
        apply(&sealed, Event::Authorize(1)),
        Err(Error::Phase)
    ));
    let rejected = apply(&sealed, Event::Validate(false)).unwrap_or_else(|_| panic!("validate"));
    assert!(is(&rejected, |p| matches!(p, Phase::Rejected)));
    assert!(matches!(
        apply(&rejected, Event::Authorize(1)),
        Err(Error::Phase)
    ));
    assert!(matches!(apply(&rejected, Event::Cancel), Err(Error::Phase)));
    assert!(matches!(
        apply(&rejected, Event::Seal(3)),
        Err(Error::Phase)
    ));
}

/// A sealed artifact must have the admitted length; a refusal keeps the state.
#[test]
fn sealing_checks_the_admitted_length_and_refusals_keep_the_state() {
    let t = tentative(3, 10);
    assert!(matches!(apply(&t, Event::Seal(4)), Err(Error::Length)));
    assert!(matches!(
        apply(&t, Event::Validate(true)),
        Err(Error::Phase)
    ));
    let s = apply(&t, Event::Seal(3)).unwrap_or_else(|_| panic!("seal"));
    assert!(matches!(apply(&s, Event::Seal(3)), Err(Error::Phase)));
}

/// Identities are issued only below `last`: the last issuable identity is spent,
/// then sealing is refused as exhausted and the counter does not wrap.
#[test]
fn identity_exhaustion_is_typed_and_never_wraps() {
    let one = tentative(1, 1);
    let sealed = apply(&one, Event::Seal(1)).unwrap_or_else(|_| panic!("first identity"));
    assert_eq!(sealed.artifact, 0);
    assert_eq!(sealed.next, 1);
    assert!(matches!(apply(&sealed, Event::Seal(1)), Err(Error::Phase)));
    let spent = tentative(1, 0);
    assert!(matches!(
        apply(&spent, Event::Seal(1)),
        Err(Error::Exhausted)
    ));
    let max = tentative(1, usize::MAX);
    let sealed = apply(&max, Event::Seal(1)).unwrap_or_else(|_| panic!("large bound"));
    assert_eq!(sealed.next, 1);
}
