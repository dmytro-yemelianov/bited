//! Bounded physical preparation through one-element host operations.

use vdiff_contracts::initialization::{InitOutcome, InitReport, InitializationSink};

pub struct Initialization {
    cells: usize,
    spans: usize,
    failed: bool,
}

pub fn start(cells: usize, spans: usize) -> Initialization {
    Initialization {
        cells,
        spans,
        failed: false,
    }
}

fn terminal(state: &Initialization) -> bool {
    state.failed || (state.cells == 0 && state.spans == 0)
}

pub fn outcome(state: &Initialization) -> InitOutcome {
    if state.failed {
        InitOutcome::Failed
    } else if state.cells == 0 && state.spans == 0 {
        InitOutcome::Complete
    } else {
        InitOutcome::Yield
    }
}

// Caller establishes that at least one action remains and failure is not latched.
fn step<S: InitializationSink>(state: &mut Initialization, sink: &mut S) {
    if state.cells > 0 {
        if sink.push_cell() {
            state.cells -= 1;
        } else {
            state.failed = true;
        }
    } else if sink.push_span() {
        state.spans -= 1;
    } else {
        state.failed = true;
    }
}

/// Each attempted callback, including a rejection, consumes one unit.
/// Zero grants and terminal calls make no callbacks and change no state.
pub fn advance<S: InitializationSink>(
    state: &mut Initialization,
    sink: &mut S,
    grant: usize,
) -> InitReport {
    let mut used = 0;
    while used < grant {
        if terminal(state) {
            break;
        }
        step(state, sink);
        used += 1;
    }
    InitReport {
        work_used: used,
        outcome: outcome(state),
    }
}
