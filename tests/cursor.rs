use bited::{Cursor, CursorError, CursorErrorKind, DecodeError, DecodeErrorKind, DecodePolicy};

#[test]
fn borrowed_extents_eof_and_overflow_requests_are_atomic() {
    let input = [10, 20, 30];
    let mut cursor = Cursor::new(&input);
    assert_eq!((cursor.position(), cursor.remaining()), (0, 3));
    let empty = cursor.take(0).unwrap();
    assert!(empty.is_empty());
    let prefix = cursor.take(2).unwrap();
    assert_eq!(prefix, &[10, 20]);
    assert_eq!(prefix.as_ptr(), input.as_ptr());
    let saved = cursor;
    assert_eq!(
        cursor.take(usize::MAX),
        Err(CursorError {
            offset: 2,
            kind: CursorErrorKind::Insufficient {
                requested: usize::MAX,
                remaining: 1,
            },
        })
    );
    assert_eq!(cursor, saved);
    assert_eq!(cursor.read_u8(), Ok(30));
    assert_eq!((cursor.position(), cursor.remaining()), (3, 0));
    assert!(cursor.remaining_bytes().is_empty());
    assert_eq!(cursor.take(0), Ok(&[][..]));
    assert_eq!(
        cursor.read_u8(),
        Err(CursorError {
            offset: 3,
            kind: CursorErrorKind::Insufficient {
                requested: 1,
                remaining: 0,
            },
        })
    );
    assert_eq!(cursor.position(), 3);
}

#[test]
fn failed_integer_attempt_keeps_position_and_relative_consumption() {
    let input = [42, 0x80, 0, 0xac, 2, 127];
    let mut cursor = Cursor::new(&input);
    assert_eq!(cursor.read_u8(), Ok(42));
    let saved = cursor;
    assert_eq!(
        cursor.read_u64(DecodePolicy::Canonical),
        Err(CursorError {
            offset: 1,
            kind: CursorErrorKind::Decode(DecodeError {
                kind: DecodeErrorKind::NonCanonical,
                consumed: 2,
            }),
        })
    );
    assert_eq!(cursor, saved);
    let zero = cursor.read_u32(DecodePolicy::BoundedNonCanonical).unwrap();
    assert_eq!((zero.value, zero.consumed, zero.canonical), (0, 2, false));
    assert_eq!(cursor.read_u64(DecodePolicy::Canonical).unwrap().value, 300);
    assert_eq!(cursor.read_u32(DecodePolicy::Canonical).unwrap().value, 127);
    assert_eq!(cursor.position(), input.len());
    assert_eq!(
        cursor.read_u64(DecodePolicy::Canonical),
        Err(CursorError {
            offset: input.len(),
            kind: CursorErrorKind::Decode(DecodeError {
                kind: DecodeErrorKind::Truncated,
                consumed: 0,
            }),
        })
    );
    assert_eq!(cursor.position(), input.len());
}

// Independent widened arithmetic oracle: no call to the codec under test.
fn integer_oracle(
    bytes: &[u8],
    width: usize,
    policy: DecodePolicy,
) -> Result<(u64, usize, bool), DecodeError> {
    let limit = width.div_ceil(7);
    let last_max = if width == 32 { 15 } else { 1 };
    let mut value = 0u128;
    for (i, &byte) in bytes.iter().take(limit).enumerate() {
        let payload = byte % 128;
        let error = |kind| {
            Err(DecodeError {
                kind,
                consumed: i + 1,
            })
        };
        if i + 1 == limit && payload > last_max {
            return error(DecodeErrorKind::Overflow);
        }
        if i + 1 == limit && byte >= 128 {
            return error(DecodeErrorKind::TooLong);
        }
        value += u128::from(payload) * 128u128.pow(i as u32);
        if byte < 128 {
            let canonical = i == 0 || payload != 0;
            if !canonical && policy == DecodePolicy::Canonical {
                return error(DecodeErrorKind::NonCanonical);
            }
            return Ok((value as u64, i + 1, canonical));
        }
    }
    Err(DecodeError {
        kind: DecodeErrorKind::Truncated,
        consumed: bytes.len().min(limit),
    })
}

#[test]
fn state_sequences_match_independent_cursor_and_integer_models() {
    let mut seed = 0x4355_5253_4f52_3031u64;
    for _ in 0..1000 {
        let mut input = [0; 32];
        for byte in &mut input {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *byte = seed as u8;
        }
        let mut cursor = Cursor::new(&input);
        let mut position = 0;
        for step in 0..64 {
            let operation = input[step % input.len()] as usize % 4;
            let suffix = &input[position..];
            let saved = cursor;
            if operation == 0 {
                let count = if step % 7 == 0 { usize::MAX } else { step % 6 };
                match cursor.take(count) {
                    Ok(bytes) => {
                        assert!(count <= suffix.len());
                        assert_eq!(bytes, &suffix[..count]);
                        position += count;
                    }
                    Err(error) => {
                        assert!(count > suffix.len());
                        assert_eq!(error.offset, position);
                        assert_eq!(
                            error.kind,
                            CursorErrorKind::Insufficient {
                                requested: count,
                                remaining: suffix.len()
                            }
                        );
                        assert_eq!(cursor, saved);
                    }
                }
            } else if operation == 1 {
                match suffix.first() {
                    Some(&byte) => {
                        assert_eq!(cursor.read_u8(), Ok(byte));
                        position += 1;
                    }
                    None => {
                        assert!(cursor.read_u8().is_err());
                        assert_eq!(cursor, saved);
                    }
                }
            } else {
                let policy = if step % 2 == 0 {
                    DecodePolicy::Canonical
                } else {
                    DecodePolicy::BoundedNonCanonical
                };
                let width = if operation == 2 { 32 } else { 64 };
                let expected = integer_oracle(suffix, width, policy);
                let actual = if width == 32 {
                    cursor
                        .read_u32(policy)
                        .map(|d| (u64::from(d.value), d.consumed, d.canonical))
                } else {
                    cursor
                        .read_u64(policy)
                        .map(|d| (d.value, d.consumed, d.canonical))
                };
                assert_eq!(
                    actual,
                    expected.map_err(|error| CursorError {
                        offset: position,
                        kind: CursorErrorKind::Decode(error)
                    })
                );
                if let Ok((_, consumed, _)) = expected {
                    position += consumed;
                } else {
                    assert_eq!(cursor, saved);
                }
            }
            assert_eq!(cursor.position(), position);
            assert_eq!(cursor.remaining(), input.len() - position);
            assert_eq!(cursor.remaining_bytes(), &input[position..]);
        }
    }
}

#[test]
fn every_width_limit_byte_preserves_decoder_errors() {
    for width in [32usize, 64] {
        let limit = width.div_ceil(7);
        for last in 0..=255 {
            let mut input = [0x80; 14];
            input[0] = 42;
            input[limit] = last;
            for policy in [DecodePolicy::Canonical, DecodePolicy::BoundedNonCanonical] {
                let mut cursor = Cursor::new(&input[..limit + 3]);
                assert_eq!(cursor.read_u8(), Ok(42));
                let saved = cursor;
                let expected = integer_oracle(&input[1..limit + 3], width, policy);
                let actual = if width == 32 {
                    cursor
                        .read_u32(policy)
                        .map(|d| (u64::from(d.value), d.consumed, d.canonical))
                } else {
                    cursor
                        .read_u64(policy)
                        .map(|d| (d.value, d.consumed, d.canonical))
                };
                assert_eq!(
                    actual,
                    expected.map_err(|error| CursorError {
                        offset: 1,
                        kind: CursorErrorKind::Decode(error)
                    })
                );
                if let Ok((_, consumed, _)) = expected {
                    assert_eq!(cursor.position(), 1 + consumed);
                } else {
                    assert_eq!(cursor, saved);
                }
            }
        }
    }
}
