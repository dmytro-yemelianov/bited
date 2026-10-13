//! The commit lifecycle of one sealed artifact (ADR 0021). Tentative admission
//! precedes sealing; final validation, the single-use authorization and the commit
//! follow in that order. Each transition is a pure function of a state value: a
//! refused transition returns its error and the caller keeps the state it passed,
//! so no failure changes the lifecycle.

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

/// Lifecycle state. Identities are issued only while `next < last`, so the counter
/// never wraps and an exhausted lifecycle refuses to seal.
#[derive(Clone, Copy)]
pub struct State {
    pub phase: Phase,
    pub expected: usize,
    pub next: usize,
    pub last: usize,
    pub artifact: usize,
    pub destination: usize,
}

/// One caller event. Commit names the artifact and destination it binds.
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

/// Tentative admission: the artifact length the lifecycle expects, and the
/// identities it may issue below `last`.
pub fn admit(expected: usize, last: usize) -> State {
    State {
        phase: Phase::Tentative,
        expected,
        next: 0,
        last,
        artifact: 0,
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
        next: state.next,
        last: state.last,
        artifact: state.artifact,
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
    if state.next < state.last {
        Ok(State {
            phase: Phase::Sealed,
            expected: state.expected,
            next: state.next + 1,
            last: state.last,
            artifact: state.next,
            destination: state.destination,
        })
    } else {
        Err(Error::Exhausted)
    }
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
        next: state.next,
        last: state.last,
        artifact: state.artifact,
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
    if artifact != state.artifact || destination != state.destination {
        return Err(Error::Binding);
    }
    Ok(moved(state, Phase::Committed))
}
