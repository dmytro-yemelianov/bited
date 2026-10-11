use vdiff_contracts::span::{Kind, NormalizeError, Span};

pub(crate) fn same_kind(a: Kind, b: Kind) -> bool {
    match a {
        Kind::Keep => matches!(b, Kind::Keep),
        Kind::Delete => matches!(b, Kind::Delete),
        Kind::Insert => matches!(b, Kind::Insert),
    }
}

/// Places `span` in front of the canonical spans `spans[head..]`, merging it
/// into `spans[head]` when the kinds match. The caller guarantees
/// `0 < head <= spans.len()`.
fn prepend(spans: &mut [Span], head: usize, span: Span) -> Result<usize, NormalizeError> {
    if span.len == 0 {
        return Err(NormalizeError::ZeroLength);
    }
    if head < spans.len() && same_kind(span.kind, spans[head].kind) {
        let next = spans[head].len;
        if span.len > usize::MAX - next {
            return Err(NormalizeError::LengthOverflow);
        }
        spans[head] = Span {
            kind: span.kind,
            len: span.len + next,
        };
        return Ok(head);
    }
    spans[head - 1] = span;
    Ok(head - 1)
}

/// Normalizes spans in place: rejects empty spans and merges adjacent spans
/// of the same kind, preserving meaning and cost.
///
/// Spans are processed from the end. Success returns `start`; the canonical
/// program is `spans[start..]` and every entry before `start` is unchanged.
/// Error leaves the slice contents unspecified. The first error found from
/// the end is reported: a zero-length span, or a merged length that does not
/// fit in `usize`.
pub fn normalize(spans: &mut [Span]) -> Result<usize, NormalizeError> {
    let mut head = spans.len();
    let mut i = spans.len();
    while i > 0 {
        i -= 1;
        match prepend(spans, head, spans[i]) {
            Ok(next) => head = next,
            Err(e) => return Err(e),
        }
    }
    Ok(head)
}
