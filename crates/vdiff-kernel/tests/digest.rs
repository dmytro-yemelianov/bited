use vdiff_kernel::digest::{advance, done, offset, start};

/// Drives a scan with a grant pattern over `input`, feeding each reported chunk
/// in order. Returns the concatenated chunks and the total work.
fn drive(input: &[u8], grants: &[usize]) -> (Vec<u8>, usize) {
    let mut scan = start(input.len());
    let mut fed = Vec::new();
    let mut work = 0;
    let mut k = 0;
    while !done(scan) {
        let grant = grants[k % grants.len()];
        k += 1;
        let before = offset(scan);
        let (chunk, next) = advance(scan, grant);
        assert!(chunk <= grant, "chunk within grant");
        assert_eq!(offset(next), before + chunk, "offset moves by the chunk");
        fed.extend_from_slice(&input[before..before + chunk]);
        work += chunk;
        scan = next;
        assert!(k < 10_000, "a grant pattern must finish");
    }
    (fed, work)
}

#[test]
fn chunks_partition_every_input_under_every_grant_pattern() {
    for len in [0usize, 1, 2, 7, 64, 255] {
        let input: Vec<u8> = (0..len).map(|i| (i * 7 + 1) as u8).collect();
        for grants in [
            &[1][..],
            &[2, 3][..],
            &[7][..],
            &[1000][..],
            &[1, 64, 5][..],
        ] {
            let (fed, work) = drive(&input, grants);
            assert_eq!(fed, input, "len {len} grants {grants:?}");
            assert_eq!(work, len, "len {len} grants {grants:?}");
        }
    }
}

#[test]
fn zero_grant_reports_nothing_and_a_finished_scan_stays_finished() {
    let scan = start(3);
    let (chunk, scan) = advance(scan, 0);
    assert_eq!(chunk, 0);
    assert_eq!(offset(scan), 0);
    let (chunk, scan) = advance(scan, 9);
    assert_eq!(chunk, 3);
    assert!(done(scan));
    let (chunk, scan) = advance(scan, 9);
    assert_eq!(chunk, 0);
    assert!(done(scan));
}
