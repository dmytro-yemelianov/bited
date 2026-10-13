use vdiff_check::{encoding, plan::validate};
use vdiff_contracts::encoding::DigestProvider;
use vdiff_contracts::plan::PolicyId;
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::Limits;
use vdiff_host::sha256::Sha256;
use vdiff_host::StreamingDigest;

fn hex(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or_else(|_| panic!("hex"));
    }
    out
}

/// FIPS 180-4 example messages, including the 896-bit and million-byte messages.
#[test]
fn nist_vectors() {
    let million = vec![b'a'; 1_000_000];
    let cases: [(&[u8], &str); 5] = [
        (&b""[..], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (&b"abc"[..], "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            &b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"[..],
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            &b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"[..],
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
        (&million[..], "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
    ];
    for (input, expected) in cases {
        assert_eq!(Sha256.digest(input), hex(expected), "{} bytes", input.len());
    }
}

/// Independent reference digests (Python `hashlib`) around the padding
/// boundaries: a 55-byte message still fits its length in its block, while 56
/// and 64 bytes spill into a second block.
#[test]
fn padding_boundaries_match_an_independent_reference() {
    let cases: [(usize, &str); 8] = [
        (
            55,
            "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
        ),
        (
            56,
            "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
        ),
        (
            63,
            "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
        ),
        (
            64,
            "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
        ),
        (
            65,
            "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
        ),
        (
            119,
            "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb",
        ),
        (
            120,
            "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c",
        ),
        (
            128,
            "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e",
        ),
    ];
    for (len, expected) in cases {
        assert_eq!(
            Sha256.digest(&vec![b'a'; len]),
            hex(expected),
            "{len} bytes"
        );
    }
    let mixed: Vec<u8> = (0..300).map(|i| ((i * 7) % 256) as u8).collect();
    assert_eq!(
        Sha256.digest(&mixed),
        hex("9a76b8af8f16f19d60de2b3999c22f9d10be4395c90ea3bfc5eb6cd6254243af")
    );
}

/// Feeding the same bytes in any chunking, including empty chunks, gives the
/// one-shot digest.
#[test]
fn streaming_equals_one_shot_under_every_partition() {
    let input: Vec<u8> = (0..300).map(|i| (i * 7) as u8).collect();
    let whole = Sha256.digest(&input);
    let partitions: [Vec<usize>; 5] = [
        vec![1; 300],
        vec![7, 0, 64, 229],
        vec![65, 128, 107],
        vec![300],
        vec![0, 300, 0],
    ];
    for sizes in partitions {
        let mut state = Sha256.begin();
        let mut at = 0;
        for size in sizes.iter().copied() {
            Sha256.update(&mut state, &input[at..at + size]);
            at += size;
        }
        assert_eq!(at, input.len(), "partition {sizes:?} covers the input");
        assert_eq!(Sha256.finish(state), whole, "partition {sizes:?}");
    }
}

/// The encoder writes the digests of the source, the target and the staged
/// payload, in that order, at the header's 48, 80 and 112 offsets.
#[test]
fn encoded_header_carries_the_sha256_of_each_region() {
    let source = b"abcd".to_vec();
    let target = b"abcdXY".to_vec();
    let spans = [
        Span {
            kind: Kind::Keep,
            len: 4,
        },
        Span {
            kind: Kind::Insert,
            len: 2,
        },
    ];
    let limits = Limits {
        source: 4,
        target: 6,
        operations: 2,
        payload: 20,
    };
    let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid plan"));
    let mut out = vec![0x56; 200];
    encoding::encode(&validated, limits, &mut out, &Sha256)
        .unwrap_or_else(|_| panic!("admitted encode"));
    let payload = out[144..164].to_vec();
    assert_eq!(&out[48..80], &Sha256.digest(&source)[..], "source digest");
    assert_eq!(&out[80..112], &Sha256.digest(&target)[..], "target digest");
    assert_eq!(
        &out[112..144],
        &Sha256.digest(&payload)[..],
        "payload digest"
    );
}
