use vdiff_contracts::plan::{PlanError, PlanOutcome, PlanReport, PolicyId};
use vdiff_contracts::span::same_kind;
use vdiff_contracts::span::{Kind, Span};

/// A canonical plan bound to the immutable inputs that passed byte validation.
///
/// The policy is a caller-supplied label. Neither it nor successful validation
/// grants an optimality claim. No public constructor can bypass validation.
pub struct ValidatedPlan<'a> {
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    policy: PolicyId,
}

impl<'a> ValidatedPlan<'a> {
    pub fn source(&self) -> &'a [u8] {
        self.source
    }

    pub fn target(&self) -> &'a [u8] {
        self.target
    }

    pub fn spans(&self) -> &'a [Span] {
        self.spans
    }

    pub fn policy(&self) -> PolicyId {
        self.policy
    }
}

/// Unit-local cursor. `index` is the head span, `s` and `t` the consumed input
/// lengths, `offset` the KEEP bytes already compared. See ADR 0013.
#[derive(Clone, Copy)]
struct Cursor {
    index: usize,
    s: usize,
    t: usize,
    previous: Option<Kind>,
    offset: usize,
    comparing: bool,
    error: Option<PlanError>,
    complete: bool,
}

/// A borrowed checking session. Only `start` creates one, and only `into_plan`
/// turns a completed session into a handle.
pub struct CheckSession<'a> {
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    policy: PolicyId,
    cursor: Cursor,
}

/// Construction performs no scan; the inputs are only read by units.
pub fn start<'a>(
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    policy: PolicyId,
) -> CheckSession<'a> {
    CheckSession {
        source,
        target,
        spans,
        policy,
        cursor: Cursor {
            index: 0,
            s: 0,
            t: 0,
            previous: None,
            offset: 0,
            comparing: false,
            error: None,
            complete: false,
        },
    }
}

fn terminal(cursor: &Cursor) -> bool {
    cursor.error.is_some() || cursor.complete
}

fn outcome(cursor: &Cursor) -> PlanOutcome {
    match cursor.error {
        Some(e) => PlanOutcome::Failed(e),
        None => {
            if cursor.complete {
                PlanOutcome::Complete
            } else {
                PlanOutcome::Yield
            }
        }
    }
}

// Checks one span with the strict precedence: zero length, adjacent kind,
// source bounds, target bounds. DELETE and INSERT finish here; KEEP enters byte mode.
fn inspect(source: &[u8], target: &[u8], spans: &[Span], cursor: Cursor) -> Cursor {
    let mut c = cursor;
    let span = spans[c.index];
    if span.len == 0 {
        c.error = Some(PlanError::ZeroLength);
        return c;
    }
    if let Some(kind) = c.previous {
        if same_kind(kind, span.kind) {
            c.error = Some(PlanError::AdjacentKind);
            return c;
        }
    }
    match span.kind {
        Kind::Keep => {
            if span.len > source.len() - c.s {
                c.error = Some(PlanError::SourceOverrun);
                return c;
            }
            if span.len > target.len() - c.t {
                c.error = Some(PlanError::TargetOverrun);
                return c;
            }
            c.comparing = true;
            c.offset = 0;
            c
        }
        Kind::Delete => {
            if span.len > source.len() - c.s {
                c.error = Some(PlanError::SourceOverrun);
                return c;
            }
            c.s += span.len;
            c.index += 1;
            c.previous = Some(Kind::Delete);
            c
        }
        Kind::Insert => {
            if span.len > target.len() - c.t {
                c.error = Some(PlanError::TargetOverrun);
                return c;
            }
            c.t += span.len;
            c.index += 1;
            c.previous = Some(Kind::Insert);
            c
        }
    }
}

// Compares exactly one byte of the head KEEP span. The last byte completes it.
fn compare(source: &[u8], target: &[u8], spans: &[Span], cursor: Cursor) -> Cursor {
    let mut c = cursor;
    let span = spans[c.index];
    if source[c.s + c.offset] != target[c.t + c.offset] {
        c.error = Some(PlanError::UnequalKeep);
        return c;
    }
    if c.offset + 1 == span.len {
        c.s += span.len;
        c.t += span.len;
        c.index += 1;
        c.previous = Some(Kind::Keep);
        c.offset = 0;
        c.comparing = false;
        c
    } else {
        c.offset += 1;
        c
    }
}

// Exact coverage: source remainder precedes target remainder.
fn finish(source: &[u8], target: &[u8], cursor: Cursor) -> Cursor {
    let mut c = cursor;
    if c.s != source.len() {
        c.error = Some(PlanError::SourceRemainder);
        return c;
    }
    if c.t != target.len() {
        c.error = Some(PlanError::TargetRemainder);
        return c;
    }
    c.complete = true;
    c
}

/// One work unit. A terminal session is returned unchanged.
fn unit<'a>(session: CheckSession<'a>) -> CheckSession<'a> {
    let CheckSession {
        source,
        target,
        spans,
        policy,
        cursor,
    } = session;
    let next = if terminal(&cursor) {
        cursor
    } else if cursor.comparing {
        compare(source, target, spans, cursor)
    } else if cursor.index == spans.len() {
        finish(source, target, cursor)
    } else {
        inspect(source, target, spans, cursor)
    };
    CheckSession {
        source,
        target,
        spans,
        policy,
        cursor: next,
    }
}

/// Performs at most `grant` units. A failed unit is charged. A terminal session
/// charges nothing, so repeated calls leave it unchanged.
pub fn advance<'a>(session: CheckSession<'a>, grant: usize) -> (PlanReport, CheckSession<'a>) {
    let mut session = session;
    let mut used = 0;
    while used < grant && !terminal(&session.cursor) {
        session = unit(session);
        used += 1;
    }
    let report = PlanReport {
        work_used: used,
        outcome: outcome(&session.cursor),
    };
    (report, session)
}

// Precondition: the session is terminal. Without an error it is complete.
fn conclude<'a>(session: CheckSession<'a>) -> Result<ValidatedPlan<'a>, PlanError> {
    let CheckSession {
        source,
        target,
        spans,
        policy,
        cursor,
    } = session;
    match cursor.error {
        Some(e) => Err(e),
        None => Ok(ValidatedPlan {
            source,
            target,
            spans,
            policy,
        }),
    }
}

/// Consumes a terminal session. A nonterminal session yields `None` and its
/// borrows are released, so it cannot be resumed from this value.
pub fn into_plan<'a>(session: CheckSession<'a>) -> Option<Result<ValidatedPlan<'a>, PlanError>> {
    if terminal(&session.cursor) {
        Some(conclude(session))
    } else {
        None
    }
}

/// Validate all ranges, KEEP byte equality, canonicality, and full coverage.
///
/// Error precedence is left to right: zero length, adjacent kind, source
/// bounds, target bounds, then KEEP comparison. At end, source remainder
/// precedes target remainder. The function runs the checking units to a
/// terminal state. It does not allocate or mutate inputs. Caller quotas and
/// encoder storage admission are separate obligations.
pub fn validate<'a>(
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    policy: PolicyId,
) -> Result<ValidatedPlan<'a>, PlanError> {
    let mut session = start(source, target, spans, policy);
    while !terminal(&session.cursor) {
        session = unit(session);
    }
    conclude(session)
}
