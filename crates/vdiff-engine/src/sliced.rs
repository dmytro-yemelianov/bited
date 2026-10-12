//! A borrowed, allocation-free reference session. Each work unit writes one DP
//! cell or attempts one traceback transition. See ADR 0010.

use crate::dp;
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::slicing::{DiffOutcome, DiffReport};
use vdiff_contracts::span::Span;

pub struct Session<'a> {
    source: &'a [u8],
    target: &'a [u8],
    table: &'a mut [usize],
    out: &'a mut [Span],
    cursor: Cursor,
}

struct Cursor {
    i: usize,
    j: usize,
    row: usize,
    spans: usize,
    processed: usize,
    filling: bool,
    failed: bool,
}

/// Check workspace before writing; construction performs no input scan.
pub fn start<'a>(
    source: &'a [u8],
    target: &'a [u8],
    table: &'a mut [usize],
    out: &'a mut [Span],
) -> Result<Session<'a>, DiffError> {
    let size = match dp::cells(source.len(), target.len()) {
        Ok(size) => size,
        Err(e) => return Err(e),
    };
    if table.len() < size {
        return Err(DiffError::Workspace);
    }
    let width = target.len() + 1;
    Ok(Session {
        source,
        target,
        table,
        out,
        cursor: Cursor {
            i: source.len(),
            j: target.len(),
            row: size - width,
            spans: 0,
            processed: 0,
            filling: true,
            failed: false,
        },
    })
}

fn terminal(cursor: &Cursor, n: usize, m: usize) -> bool {
    cursor.failed || (!cursor.filling && cursor.i == n && cursor.j == m)
}

fn outcome(cursor: &Cursor, n: usize, m: usize) -> DiffOutcome {
    if cursor.failed {
        DiffOutcome::Failed(DiffError::OutputCapacity)
    } else if terminal(cursor, n, m) {
        DiffOutcome::Complete(cursor.spans)
    } else {
        DiffOutcome::Yield
    }
}

// Only called on a nonterminal, reachable session.
fn step(session: Session<'_>) -> Session<'_> {
    let Session {
        source,
        target,
        table,
        out,
        mut cursor,
    } = session;
    if cursor.filling {
        let value = dp::cell(source, target, table, cursor.i, cursor.j, cursor.row);
        table[cursor.row + cursor.j] = value;
        if cursor.j > 0 {
            cursor.j -= 1;
        } else if cursor.i > 0 {
            cursor.i -= 1;
            cursor.row -= target.len() + 1;
            cursor.j = target.len();
        } else {
            cursor.filling = false;
            cursor.i = 0;
            cursor.j = 0;
            cursor.row = 0;
        }
    } else {
        let kind = dp::choose(source, target, table, cursor.i, cursor.j, cursor.row);
        match dp::push(out, cursor.spans, kind) {
            Err(_) => cursor.failed = true,
            Ok(spans) => {
                cursor.spans = spans;
                let (i, j, row) =
                    dp::advance(cursor.i, cursor.j, cursor.row, target.len() + 1, kind);
                cursor.i = i;
                cursor.j = j;
                cursor.row = row;
                cursor.processed += 1;
            }
        }
    }
    Session {
        source,
        target,
        table,
        out,
        cursor,
    }
}

/// Minimum useful positive grant: one. The failing transition is charged too.
/// Repeated terminal calls and zero grants perform no work or buffer mutation.
pub fn advance(mut session: Session<'_>, grant: usize) -> (DiffReport, Session<'_>) {
    let mut used = 0;
    while used < grant {
        if terminal(&session.cursor, session.source.len(), session.target.len()) {
            break;
        }
        session = step(session);
        used += 1;
    }
    let report = DiffReport {
        work_used: used,
        outcome: outcome(&session.cursor, session.source.len(), session.target.len()),
    };
    (report, session)
}

/// Consume the session to expose completed output. A nonterminal or failed
/// session returns None and releases its borrows; it cannot then be resumed.
pub fn into_output(session: Session<'_>) -> Option<&[Span]> {
    let Session {
        source,
        target,
        out,
        cursor,
        ..
    } = session;
    if !cursor.failed && terminal(&cursor, source.len(), target.len()) {
        Some(&out[..cursor.spans])
    } else {
        None
    }
}
