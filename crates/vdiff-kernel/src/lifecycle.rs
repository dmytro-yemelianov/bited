//! The commit lifecycle of one sealed artifact (ADR 0021), and the issuer that gives
//! each lifecycle a fresh identity. Tentative admission precedes sealing; final
//! validation, the single-use authorization and the commit follow in that order.
//! Each transition is a pure function of a state value: a refused transition returns
//! its error and the caller keeps the state it passed. The state's fields are private
//! and it is not `Copy`, so only `admit` and `step` produce states, and a committed
//! state cannot be written by hand.

/// Lifecycle phase. `Committed`, `Cancelled` and `Rejected` are terminal.
#[derive(Clone, Copy)]
pub enum Phase {
    Tentative,
    Sealed,
    Validated,
    Authorized,
    Committed,
    Cancelled,
    Rejected,
}

/// Lifecycle state. `identity` is the artifact identity the host supplied at
/// admission; a commit must name it.
pub struct State {
    phase: Phase,
    expected: usize,
    identity: usize,
    destination: usize,
}

impl State {
    pub fn phase(&self) -> Phase {
        self.phase
    }

    pub fn expected(&self) -> usize {
        self.expected
    }

    pub fn identity(&self) -> usize {
        self.identity
    }

    pub fn destination(&self) -> usize {
        self.destination
    }
}

/// One caller event. Commit names the artifact identity and destination it binds.
#[derive(Clone, Copy)]
pub enum Event {
    Seal(usize),
    Validate(bool),
    Authorize(usize),
    Cancel,
    Commit(usize, usize),
}

/// Refusals. Each names the rule that failed, so no two rules share a value.
#[derive(Clone, Copy)]
pub enum Error {
    Length,
    Exhausted,
    Phase,
    Cutoff,
    Binding,
    Duplicate,
}

/// Identities for lifecycles, issued in `first..last`. An issuer is consumed by
/// `issue`, so it cannot be copied into two sequences that would reuse identities.
pub struct Issuer {
    next: usize,
    last: usize,
}

/// An issuer over `first..last`. Identities are never reused and never wrap.
pub fn issuer(first: usize, last: usize) -> Issuer {
    Issuer { next: first, last }
}

/// Issues the next identity and the issuer that continues after it. When no
/// identity below `last` remains, the issue is refused with `Exhausted`.
pub fn issue(issuer: Issuer) -> Result<(usize, Issuer), Error> {
    if issuer.next < issuer.last {
        Ok((
            issuer.next,
            Issuer {
                next: issuer.next + 1,
                last: issuer.last,
            },
        ))
    } else {
        Err(Error::Exhausted)
    }
}

/// Tentative admission: the identity this lifecycle carries and the artifact length
/// it expects. Nothing is sealed or valid yet.
pub fn admit(identity: usize, expected: usize) -> State {
    State {
        phase: Phase::Tentative,
        expected,
        identity,
        destination: 0,
    }
}

pub fn step(state: &State, event: Event) -> Result<State, Error> {
    match event {
        Event::Seal(len) => seal(state, len),
        Event::Validate(ok) => validate(state, ok),
        Event::Authorize(destination) => authorize(state, destination),
        Event::Cancel => cancel(state),
        Event::Commit(artifact, destination) => commit(state, artifact, destination),
    }
}

fn moved(state: &State, phase: Phase) -> State {
    State {
        phase,
        expected: state.expected,
        identity: state.identity,
        destination: state.destination,
    }
}

fn seal(state: &State, len: usize) -> Result<State, Error> {
    if !matches!(state.phase, Phase::Tentative) {
        return Err(Error::Phase);
    }
    if len != state.expected {
        return Err(Error::Length);
    }
    Ok(moved(state, Phase::Sealed))
}

fn validate(state: &State, ok: bool) -> Result<State, Error> {
    if !matches!(state.phase, Phase::Sealed) {
        return Err(Error::Phase);
    }
    if ok {
        Ok(moved(state, Phase::Validated))
    } else {
        Ok(moved(state, Phase::Rejected))
    }
}

fn authorize(state: &State, destination: usize) -> Result<State, Error> {
    if !matches!(state.phase, Phase::Validated) {
        return Err(Error::Phase);
    }
    Ok(State {
        phase: Phase::Authorized,
        expected: state.expected,
        identity: state.identity,
        destination,
    })
}

fn cancel(state: &State) -> Result<State, Error> {
    match state.phase {
        Phase::Tentative | Phase::Sealed | Phase::Validated => Ok(moved(state, Phase::Cancelled)),
        Phase::Authorized => Err(Error::Cutoff),
        Phase::Committed | Phase::Cancelled | Phase::Rejected => Err(Error::Phase),
    }
}

fn commit(state: &State, artifact: usize, destination: usize) -> Result<State, Error> {
    if matches!(state.phase, Phase::Committed) {
        return Err(Error::Duplicate);
    }
    if !matches!(state.phase, Phase::Authorized) {
        return Err(Error::Phase);
    }
    if artifact != state.identity || destination != state.destination {
        return Err(Error::Binding);
    }
    Ok(moved(state, Phase::Committed))
}
