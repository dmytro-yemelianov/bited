use vdiff_contracts::workspace::{StorageError, WorkspaceLayout, WorkspaceLimits};
use vdiff_kernel::workspace::reference_storage;

fn error(e: StorageError) -> &'static str {
    match e {
        StorageError::SizeOverflow => "sizeOverflow",
        StorageError::CellLimit => "cellLimit",
        StorageError::SpanLimit => "spanLimit",
        StorageError::AllocationLimit => "allocationLimit",
        StorageError::ByteLimit => "byteLimit",
    }
}

fn number(s: &str) -> usize {
    match s {
        "MAX" => usize::MAX,
        "HALF" => usize::MAX / 2,
        _ if s.starts_with("MAX-") => usize::MAX - s[4..].parse::<usize>().unwrap(),
        _ => s.parse().unwrap(),
    }
}

fn outcome(
    n: usize,
    m: usize,
    l: WorkspaceLayout,
    q: WorkspaceLimits,
) -> Result<(usize, usize, usize), &'static str> {
    reference_storage(n, m, l, q)
        .map(|s| (s.cells, s.spans, s.bytes))
        .map_err(error)
}

#[test]
fn shared_workspace_cases() {
    for line in include_str!("../../../conformance/workspace.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 13);
        let l = WorkspaceLayout {
            cell_bytes: number(f[3]),
            span_bytes: number(f[4]),
            allocation_max: number(f[5]),
        };
        let q = WorkspaceLimits {
            cells: number(f[6]),
            spans: number(f[7]),
            bytes: number(f[8]),
        };
        let expected = if f[9] == "ok" {
            Ok((number(f[10]), number(f[11]), number(f[12])))
        } else {
            Err(f[9])
        };
        assert_eq!(
            outcome(number(f[1]), number(f[2]), l, q),
            expected,
            "{}",
            f[0]
        );
    }
}

fn oracle(
    n: usize,
    m: usize,
    l: WorkspaceLayout,
    q: WorkspaceLimits,
) -> Result<(usize, usize, usize), &'static str> {
    let max = usize::MAX as u128;
    let cells = (n as u128 + 1)
        .checked_mul(m as u128 + 1)
        .ok_or("sizeOverflow")?;
    if cells > max {
        return Err("sizeOverflow");
    }
    if cells > q.cells as u128 {
        return Err("cellLimit");
    }
    let spans = n as u128 + m as u128;
    if spans > max {
        return Err("sizeOverflow");
    }
    if spans > q.spans as u128 {
        return Err("spanLimit");
    }
    let table = cells * l.cell_bytes as u128;
    if table > max {
        return Err("sizeOverflow");
    }
    if table > l.allocation_max as u128 {
        return Err("allocationLimit");
    }
    let span_bytes = spans * l.span_bytes as u128;
    if span_bytes > max {
        return Err("sizeOverflow");
    }
    if span_bytes > l.allocation_max as u128 {
        return Err("allocationLimit");
    }
    let bytes = table + span_bytes;
    if bytes > max {
        return Err("sizeOverflow");
    }
    if bytes > q.bytes as u128 {
        return Err("byteLimit");
    }
    Ok((cells as usize, spans as usize, bytes as usize))
}

#[test]
fn independent_wide_arithmetic_oracle() {
    let lengths = [0, 1, 2, 7, usize::MAX / 2, usize::MAX - 1, usize::MAX];
    let sizes = [0, 1, 8, 16, usize::MAX / 2, usize::MAX];
    for n in lengths {
        for m in lengths {
            for cell_bytes in sizes {
                for span_bytes in sizes {
                    for allocation_max in [0, 16, usize::MAX / 2, usize::MAX] {
                        let l = WorkspaceLayout {
                            cell_bytes,
                            span_bytes,
                            allocation_max,
                        };
                        for (cells, spans, bytes) in [
                            (usize::MAX, usize::MAX, usize::MAX),
                            (12, 7, 176),
                            (9, 3, 72),
                            (0, 0, 0),
                        ] {
                            let q = WorkspaceLimits {
                                cells,
                                spans,
                                bytes,
                            };
                            assert_eq!(outcome(n, m, l, q), oracle(n, m, l, q),
                    "{n} {m} {cell_bytes} {span_bytes} {allocation_max} {cells} {spans} {bytes}");
                        }
                    }
                }
            }
        }
    }
    for n in 0..16 {
        for m in 0..16 {
            let l = WorkspaceLayout {
                cell_bytes: 8,
                span_bytes: 16,
                allocation_max: usize::MAX,
            };
            let cells = (n + 1) * (m + 1);
            let spans = n + m;
            let exact = cells * 8 + spans * 16;
            for bytes in [exact - 1, exact, exact + 1] {
                let q = WorkspaceLimits {
                    cells,
                    spans,
                    bytes,
                };
                assert_eq!(outcome(n, m, l, q), oracle(n, m, l, q));
            }
        }
    }
}
