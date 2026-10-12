use vdiff_contracts::plan::PolicyId;
use vdiff_contracts::span::{Kind, Span};
use vdiff_kernel::admission::reference_cells;

#[test]
fn admitted_count_drives_reference_engine() {
    for (source, target) in [
        (b"".as_slice(), b"".as_slice()),
        (b"ab", b"bb"),
        (b"", b"insert"),
        (b"delete", b""),
    ] {
        let count = reference_cells(source.len(), target.len(), 100)
            .unwrap_or_else(|_| panic!("admission"));
        assert_eq!(
            vdiff_engine::cells(source.len(), target.len()).ok(),
            Some(count)
        );
        let mut table = vec![0; count];
        let mut spans = vec![
            Span {
                kind: Kind::Keep,
                len: 0
            };
            source.len() + target.len()
        ];
        let used = vdiff_engine::diff(source, target, &mut table, &mut spans)
            .unwrap_or_else(|_| panic!("diff"));
        assert!(vdiff_check::plan::validate(
            source,
            target,
            &spans[..used],
            PolicyId::DpDeleteFirstV1
        )
        .is_ok());
        assert!(reference_cells(source.len(), target.len(), count - 1).is_err());
    }
}
