use vdiff_contracts::plan::{PlanError, PolicyId};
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

// The caller has checked both ranges before comparing their actual bytes.
fn equal_range(source: &[u8], target: &[u8], s: usize, t: usize, n: usize) -> bool {
    let mut i = 0;
    while i < n {
        if source[s + i] != target[t + i] {
            return false;
        }
        i += 1;
    }
    true
}

// s and t are within the inputs. Every addition follows a remaining-length
// check; no candidate length is used for indexing before admission.
fn check_span(
    source: &[u8],
    target: &[u8],
    span: Span,
    previous: Option<Kind>,
    s: usize,
    t: usize,
) -> Result<(usize, usize), PlanError> {
    if span.len == 0 {
        return Err(PlanError::ZeroLength);
    }
    if let Some(kind) = previous {
        if same_kind(kind, span.kind) {
            return Err(PlanError::AdjacentKind);
        }
    }
    match span.kind {
        Kind::Keep => {
            if span.len > source.len() - s {
                return Err(PlanError::SourceOverrun);
            }
            if span.len > target.len() - t {
                return Err(PlanError::TargetOverrun);
            }
            if !equal_range(source, target, s, t, span.len) {
                return Err(PlanError::UnequalKeep);
            }
            Ok((s + span.len, t + span.len))
        }
        Kind::Delete => {
            if span.len > source.len() - s {
                return Err(PlanError::SourceOverrun);
            }
            Ok((s + span.len, t))
        }
        Kind::Insert => {
            if span.len > target.len() - t {
                return Err(PlanError::TargetOverrun);
            }
            Ok((s, t + span.len))
        }
    }
}

fn check(source: &[u8], target: &[u8], spans: &[Span]) -> Result<(), PlanError> {
    let mut s = 0;
    let mut t = 0;
    let mut i = 0;
    let mut previous = None;
    while i < spans.len() {
        let span = spans[i];
        match check_span(source, target, span, previous, s, t) {
            Ok((next_s, next_t)) => {
                s = next_s;
                t = next_t;
            }
            Err(e) => return Err(e),
        }
        previous = Some(span.kind);
        i += 1;
    }
    if s != source.len() {
        return Err(PlanError::SourceRemainder);
    }
    if t != target.len() {
        return Err(PlanError::TargetRemainder);
    }
    Ok(())
}

/// Validate all ranges, KEEP byte equality, canonicality, and full coverage.
///
/// Error precedence is left to right: zero length, adjacent kind, source
/// bounds, target bounds, then KEEP comparison. At end, source remainder
/// precedes target remainder. The function does not allocate or mutate inputs.
/// Caller quotas and encoder storage admission are separate obligations.
pub fn validate<'a>(
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    policy: PolicyId,
) -> Result<ValidatedPlan<'a>, PlanError> {
    check(source, target, spans)?;
    Ok(ValidatedPlan {
        source,
        target,
        spans,
        policy,
    })
}
