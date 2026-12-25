//! Experimental length/payload frames and tagged records. This format is local
//! to MVCK; application protocols need their own compatibility specification.
#![no_std]
#![forbid(unsafe_code)]

use bited::{Cursor, CursorError, CursorErrorKind, DecodeError, DecodePolicy, Decoded};

/// A borrowed payload and the length prefix that introduced it.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Frame<'a> {
    /// Exactly the declared payload; no trailing bytes are included.
    pub payload: &'a [u8],
    /// Number of bytes in the length prefix.
    pub header_len: usize,
    /// Whether the length prefix uses the canonical representation.
    pub canonical_length: bool,
}

/// Failure of a frame attempt; the entire input cursor is preserved.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct FrameError {
    /// Absolute position where the frame attempt began.
    pub offset: usize,
    /// Failure in the order length, limit, representation, payload.
    pub kind: FrameErrorKind,
}

/// Frame errors with an explicit, target-dependent length conversion boundary.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FrameErrorKind {
    /// Original integer error; consumption remains relative to the header.
    Length(DecodeError),
    /// The decoded length exceeds the caller's maximum.
    LimitExceeded { length: u64, limit: u64 },
    /// The length fits u64 but cannot be represented by the target's usize.
    LengthNotRepresentable { length: u64 },
    /// The length is permitted and representable, but the payload is incomplete.
    TruncatedPayload { declared: u64, available: usize },
}

// The cursor integer contract guarantees that this error always wraps Decode.
// The unreachable arm is a separate source-totality proof obligation.
#[inline(always)]
fn read_length(cursor: &mut Cursor<'_>, policy: DecodePolicy) -> Result<Decoded<u64>, DecodeError> {
    match cursor.read_u64(policy) {
        Ok(decoded) => Ok(decoded),
        Err(error) => match error.kind {
            CursorErrorKind::Decode(error) => Err(error),
            CursorErrorKind::Insufficient { .. } => unreachable!(),
        },
    }
}

/// Parse one u64 length prefix and its payload, committing only on success.
/// A zero-length payload is valid. The following suffix remains available.
#[inline(always)]
pub fn read_frame<'a>(
    cursor: &mut Cursor<'a>,
    max_payload_len: u64,
    policy: DecodePolicy,
) -> Result<Frame<'a>, FrameError> {
    let offset = cursor.position();
    let mut trial = *cursor;
    let header = match read_length(&mut trial, policy) {
        Ok(header) => header,
        Err(error) => {
            return Err(FrameError {
                offset,
                kind: FrameErrorKind::Length(error),
            })
        }
    };
    if header.value > max_payload_len {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::LimitExceeded {
                length: header.value,
                limit: max_payload_len,
            },
        });
    }
    // The supported targets have 32- or 64-bit usize. Check before narrowing.
    if header.value > usize::MAX as u64 {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::LengthNotRepresentable {
                length: header.value,
            },
        });
    }
    let length = header.value as usize;
    let available = trial.remaining();
    if length > available {
        return Err(FrameError {
            offset,
            kind: FrameErrorKind::TruncatedPayload {
                declared: header.value,
                available,
            },
        });
    }
    let payload = match trial.take(length) {
        Ok(payload) => payload,
        Err(_) => unreachable!(),
    };
    *cursor = trial;
    Ok(Frame {
        payload,
        header_len: header.consumed,
        canonical_length: header.canonical,
    })
}

/// A byte tag followed by one frame; every tag value is permitted.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Record<'a> {
    pub tag: u8,
    pub frame: Frame<'a>,
}

/// A failed record attempt, including any nested absolute frame position.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct RecordError {
    pub offset: usize,
    pub kind: RecordErrorKind,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RecordErrorKind {
    Tag(CursorError),
    Frame(FrameError),
}

/// Parse a tag and frame atomically, rolling back even a successfully read tag.
#[inline(always)]
pub fn read_record<'a>(
    cursor: &mut Cursor<'a>,
    max_payload_len: u64,
    policy: DecodePolicy,
) -> Result<Record<'a>, RecordError> {
    let offset = cursor.position();
    let mut trial = *cursor;
    let tag = match trial.read_u8() {
        Ok(tag) => tag,
        Err(error) => {
            return Err(RecordError {
                offset,
                kind: RecordErrorKind::Tag(error),
            })
        }
    };
    let frame = match read_frame(&mut trial, max_payload_len, policy) {
        Ok(frame) => frame,
        Err(error) => {
            return Err(RecordError {
                offset,
                kind: RecordErrorKind::Frame(error),
            })
        }
    };
    *cursor = trial;
    Ok(Record { tag, frame })
}
