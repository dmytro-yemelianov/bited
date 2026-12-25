use bited::{CursorError, CursorErrorKind, DecodeError, DecodeErrorKind as Kind, DecodePolicy};
use bited_mvck_parsers::{Frame, FrameError, FrameErrorKind, Record, RecordError, RecordErrorKind};

#[derive(Clone, Copy)]
struct Header {
    value: u64,
    used: usize,
    canonical: bool,
}

// Independent widened-arithmetic implementation; no bited decoding function is used.
fn header(input: &[u8], policy: DecodePolicy) -> Result<Header, DecodeError> {
    let mut value = 0u128;
    for i in 0..10 {
        let Some(&byte) = input.get(i) else {
            return Err(DecodeError {
                kind: Kind::Truncated,
                consumed: i,
            });
        };
        let payload = byte % 128;
        let error = if i == 9 && payload > 1 {
            Some(Kind::Overflow)
        } else if i == 9 && byte >= 128 {
            Some(Kind::TooLong)
        } else {
            None
        };
        if let Some(kind) = error {
            return Err(DecodeError {
                kind,
                consumed: i + 1,
            });
        }
        value += u128::from(payload) * 128u128.pow(i as u32);
        if byte < 128 {
            let canonical = i == 0 || payload != 0;
            if policy == DecodePolicy::Canonical && !canonical {
                return Err(DecodeError {
                    kind: Kind::NonCanonical,
                    consumed: i + 1,
                });
            }
            return Ok(Header {
                value: value as u64,
                used: i + 1,
                canonical,
            });
        }
    }
    unreachable!()
}

pub fn frame<'a>(
    input: &'a [u8],
    position: &mut usize,
    limit: u64,
    policy: DecodePolicy,
) -> Result<Frame<'a>, FrameError> {
    let offset = *position;
    let h = header(&input[offset..], policy).map_err(|e| FrameError {
        offset,
        kind: FrameErrorKind::Length(e),
    })?;
    if h.value > limit {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::LimitExceeded {
                length: h.value,
                limit,
            },
        });
    }
    let length = usize::try_from(h.value).map_err(|_| FrameError {
        offset,
        kind: FrameErrorKind::LengthNotRepresentable { length: h.value },
    })?;
    let start = offset + h.used;
    let available = input.len() - start;
    if length > available {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::TruncatedPayload {
                declared: h.value,
                available,
            },
        });
    }
    *position = start + length;
    Ok(Frame {
        payload: &input[start..*position],
        header_len: h.used,
        canonical_length: h.canonical,
    })
}

pub fn record<'a>(
    input: &'a [u8],
    position: &mut usize,
    limit: u64,
    policy: DecodePolicy,
) -> Result<Record<'a>, RecordError> {
    let offset = *position;
    let Some(&tag) = input.get(offset) else {
        return Err(RecordError {
            offset,
            kind: RecordErrorKind::Tag(CursorError {
                offset,
                kind: CursorErrorKind::Insufficient {
                    requested: 1,
                    remaining: 0,
                },
            }),
        });
    };
    let mut trial = offset + 1;
    let frame = frame(input, &mut trial, limit, policy).map_err(|e| RecordError {
        offset,
        kind: RecordErrorKind::Frame(e),
    })?;
    *position = trial;
    Ok(Record { tag, frame })
}
