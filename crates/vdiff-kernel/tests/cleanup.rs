use vdiff_kernel::cleanup::scrub;

/// Drives `scrub` with a grant pattern (cycled) until the cursor reaches the end.
/// Returns the scrubbed buffer and the total work.
fn drive(mut buf: Vec<u8>, grants: &[usize]) -> (Vec<u8>, usize) {
    let mut next = 0;
    let mut total = 0;
    let mut k = 0;
    while next < buf.len() {
        let grant = grants[k % grants.len()];
        k += 1;
        let (used, n) = scrub(&mut buf, next, grant);
        assert!(used <= grant && used <= buf.len() - next, "bounded work");
        assert_eq!(n, next + used, "cursor advances by the work used");
        if grant > 0 {
            assert!(
                used > 0,
                "positive grant over remaining bytes makes progress"
            );
        }
        total += used;
        next = n;
    }
    (buf, total)
}

#[test]
fn drive_zeroes_everything_and_charges_the_bytes_remaining() {
    for len in [0, 1, 2, 7, 64, 255] {
        for grants in [
            &[1][..],
            &[2, 3][..],
            &[7][..],
            &[1000][..],
            &[1, 64, 5][..],
        ] {
            let (buf, total) = drive(vec![0xaa; len], grants);
            assert!(buf.iter().all(|b| *b == 0), "len {len} grants {grants:?}");
            assert_eq!(total, len, "len {len} grants {grants:?}");
        }
    }
}

#[test]
fn partitions_reach_the_same_final_buffer() {
    let source: Vec<u8> = (0..100).map(|i| i as u8 | 1).collect();
    let (a, wa) = drive(source.clone(), &[1]);
    let (b, wb) = drive(source.clone(), &[3, 40]);
    let (c, wc) = drive(source, &[97, 2]);
    assert_eq!((wa, wb, wc), (100, 100, 100));
    assert_eq!(a, b);
    assert_eq!(b, c);
}

#[test]
fn zero_grant_and_cursor_past_end_do_nothing() {
    let mut buf = vec![9, 9, 9];
    assert_eq!(scrub(&mut buf, 1, 0), (0, 1));
    assert_eq!(buf, vec![9, 9, 9]);
    assert_eq!(scrub(&mut buf, 3, 5), (0, 3));
    assert_eq!(scrub(&mut buf, 7, 5), (0, 7));
    assert_eq!(buf, vec![9, 9, 9]);
}

#[test]
fn bytes_before_the_cursor_are_zero_and_later_bytes_are_unchanged() {
    let mut buf = vec![1, 2, 3, 4, 5, 6];
    assert_eq!(scrub(&mut buf, 2, 2), (2, 4));
    assert_eq!(buf, vec![1, 2, 0, 0, 5, 6]);
    assert_eq!(scrub(&mut buf, 4, 9), (2, 6));
    assert_eq!(buf, vec![1, 2, 0, 0, 0, 0]);
}
