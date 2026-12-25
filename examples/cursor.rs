//! Retry a noncanonical integer without losing the cursor's entry position.
use bited::{Cursor, DecodePolicy};

fn main() {
    let input = [0xac, 2, 0x80, 0];
    let mut cursor = Cursor::new(&input);
    assert_eq!(cursor.read_u64(DecodePolicy::Canonical).unwrap().value, 300);
    assert_eq!(cursor.position(), 2);
    assert!(cursor.read_u64(DecodePolicy::Canonical).is_err());
    assert_eq!(cursor.position(), 2);
    let zero = cursor.read_u32(DecodePolicy::BoundedNonCanonical).unwrap();
    assert_eq!((zero.value, zero.canonical), (0, false));
    assert_eq!(cursor.remaining(), 0);
    assert_eq!(cursor.take(0).unwrap(), &[]);
    println!(
        "decoded 300 and redundant zero in {} bytes",
        cursor.position()
    );
}
