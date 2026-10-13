use vdiff_kernel::cleanup_cells::scrub_cells;

/// Drives `scrub_cells` with a grant pattern (cycled) until the cursor reaches the end.
/// Returns the scrubbed cells and the total work.
fn drive(mut cells: Vec<usize>, grants: &[usize]) -> (Vec<usize>, usize) {
    let mut next = 0;
    let mut total = 0;
    let mut k = 0;
    while next < cells.len() {
        let grant = grants[k % grants.len()];
        k += 1;
        let (used, n) = scrub_cells(&mut cells, next, grant);
        assert!(used <= grant && used <= cells.len() - next, "bounded work");
        assert_eq!(n, next + used, "cursor advances by the work used");
        if grant > 0 {
            assert!(
                used > 0,
                "positive grant over remaining cells makes progress"
            );
        }
        total += used;
        next = n;
    }
    (cells, total)
}

#[test]
fn drive_zeroes_every_cell_and_charges_the_cells_remaining() {
    for len in (0..=40).chain([64, 255]) {
        for grants in [
            &[1][..],
            &[2, 3][..],
            &[7][..],
            &[1000][..],
            &[1, 64, 5][..],
        ] {
            let (cells, total) = drive(vec![usize::MAX; len], grants);
            assert!(cells.iter().all(|c| *c == 0), "len {len} grants {grants:?}");
            assert_eq!(total, len, "len {len} grants {grants:?}");
        }
    }
}

#[test]
fn partitions_reach_the_same_final_cells() {
    let source: Vec<usize> = (0..100).map(|i| i * 3 + 1).collect();
    let (a, wa) = drive(source.clone(), &[1]);
    let (b, wb) = drive(source.clone(), &[3, 40]);
    let (c, wc) = drive(source, &[97, 2]);
    assert_eq!((wa, wb, wc), (100, 100, 100));
    assert_eq!(a, b);
    assert_eq!(b, c);
}

#[test]
fn zero_grant_and_cursor_past_end_do_nothing() {
    let mut cells = vec![9, 9, 9];
    assert_eq!(scrub_cells(&mut cells, 1, 0), (0, 1));
    assert_eq!(cells, vec![9, 9, 9]);
    assert_eq!(scrub_cells(&mut cells, 3, 5), (0, 3));
    assert_eq!(cells, vec![9, 9, 9]);
}
