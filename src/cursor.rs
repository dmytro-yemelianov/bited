//! A bounded cursor with atomic failure and borrowed output.
use crate::{decode_u32, decode_u64, DecodeError, DecodePolicy, Decoded};

/// Failure of a cursor operation; the cursor remains at its entry position.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct CursorError {
    /// Position in the original input where this operation began.
    pub offset: usize,
    /// Exact bounds failure or the original integer decoder error.
    pub kind: CursorErrorKind,
}

/// Bounds and integer failures reported by a cursor.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum CursorErrorKind {
    /// The requested extent exceeds the unconsumed input.
    Insufficient {
        /// Requested byte count.
        requested: usize,
        /// Byte count remaining at entry.
        remaining: usize,
    },
    /// Integer decoding failed; its consumption is relative to this attempt.
    Decode(DecodeError),
}

/// A position within immutable input; every failed operation preserves the cursor.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Cursor<'a> {
    input: &'a [u8],
    position: usize,
}

impl<'a> Cursor<'a> {
    /// Start at byte zero, including for empty input.
    #[inline]
    pub fn new(input: &'a [u8]) -> Self {
        Self { input, position: 0 }
    }

    /// Position of the next byte in the original input.
    #[inline]
    pub fn position(&self) -> usize {
        self.position
    }

    /// Number of bytes remaining, including zero at EOF.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.input.len() - self.position
    }

    /// Unconsumed bytes, borrowed from the original input.
    #[inline]
    pub fn remaining_bytes(&self) -> &'a [u8] {
        &self.input[self.position..]
    }

    /// Borrow exactly `count` bytes and advance, or preserve the whole cursor.
    /// Taking zero bytes succeeds at EOF; capacity is checked before addition.
    #[inline]
    pub fn take(&mut self, count: usize) -> Result<&'a [u8], CursorError> {
        let remaining = self.remaining();
        if count > remaining {
            return Err(CursorError {
                offset: self.position,
                kind: CursorErrorKind::Insufficient {
                    requested: count,
                    remaining,
                },
            });
        }
        let start = self.position;
        let end = start + count;
        self.position = end;
        Ok(&self.input[start..end])
    }

    /// Read one byte; EOF preserves the cursor and reports an insufficient extent.
    #[inline]
    pub fn read_u8(&mut self) -> Result<u8, CursorError> {
        let remaining = self.remaining();
        if remaining == 0 {
            return Err(CursorError {
                offset: self.position,
                kind: CursorErrorKind::Insufficient {
                    requested: 1,
                    remaining,
                },
            });
        }
        let byte = self.input[self.position];
        self.position += 1;
        Ok(byte)
    }

    /// Read a u32 prefix; a decoder error preserves position and relative consumption.
    #[inline]
    pub fn read_u32(&mut self, policy: DecodePolicy) -> Result<Decoded<u32>, CursorError> {
        match decode_u32(self.remaining_bytes(), policy) {
            Ok(decoded) => {
                self.position += decoded.consumed;
                Ok(decoded)
            }
            Err(error) => Err(CursorError {
                offset: self.position,
                kind: CursorErrorKind::Decode(error),
            }),
        }
    }

    /// Read a u64 prefix; a decoder error preserves position and relative consumption.
    #[inline]
    pub fn read_u64(&mut self, policy: DecodePolicy) -> Result<Decoded<u64>, CursorError> {
        match decode_u64(self.remaining_bytes(), policy) {
            Ok(decoded) => {
                self.position += decoded.consumed;
                Ok(decoded)
            }
            Err(error) => Err(CursorError {
                offset: self.position,
                kind: CursorErrorKind::Decode(error),
            }),
        }
    }
}
