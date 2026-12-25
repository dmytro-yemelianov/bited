//! Manual offset baseline with the same bited decoder and complete error contract.
use bited::{decode_u64, CursorError, CursorErrorKind, DecodePolicy};
use bited_mvck_parsers::{Frame, FrameError, FrameErrorKind, Record, RecordError, RecordErrorKind};

#[inline(always)]
pub fn frame<'a>(
    input: &'a [u8],
    position: &mut usize,
    limit: u64,
    policy: DecodePolicy,
) -> Result<Frame<'a>, FrameError> {
    let offset = *position;
    let header = decode_u64(&input[offset..], policy).map_err(|error| FrameError {
        offset,
        kind: FrameErrorKind::Length(error),
    })?;
    if header.value > limit {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::LimitExceeded {
                length: header.value,
                limit,
            },
        });
    }
    if header.value > usize::MAX as u64 {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::LengthNotRepresentable {
                length: header.value,
            },
        });
    }
    let length = header.value as usize;
    let start = offset + header.consumed;
    let available = input.len() - start;
    if length > available {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::TruncatedPayload {
                declared: header.value,
                available,
            },
        });
    }
    *position = start + length;
    Ok(Frame {
        payload: &input[start..*position],
        header_len: header.consumed,
        canonical_length: header.canonical,
    })
}

#[inline(always)]
pub fn record<'a>(
    input: &'a [u8],
    position: &mut usize,
    limit: u64,
    policy: DecodePolicy,
) -> Result<Record<'a>, RecordError> {
    let offset = *position;
    if offset == input.len() {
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
    }
    let tag = input[offset];
    let mut trial = offset + 1;
    let frame = frame(input, &mut trial, limit, policy).map_err(|error| RecordError {
        offset,
        kind: RecordErrorKind::Frame(error),
    })?;
    *position = trial;
    Ok(Record { tag, frame })
}
