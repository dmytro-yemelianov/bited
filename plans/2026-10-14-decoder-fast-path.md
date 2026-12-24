# Inline u64 Decoder Fast Path Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Remove the out-of-line call from every downstream `decode_u64` by inlining one- and two-byte successes. Keep the existing verified loop, without changes, as an out-of-line cold scan. All observable results stay identical and the Lean refinement stays closed.

**Architecture:** `decode_u64` becomes a small `#[inline]` wrapper. Its fast paths reproduce the loop's own expressions for its first one or two iterations. Every other input, including every error, falls through to the private `#[cold] #[inline(never)] decode_u64_scan`, which holds the former body verbatim. In Lean, a single lemma `decode_u64_eq_scan` proves that the extracted wrapper equals the extracted scan. The three theorems that used to unfold `decode_u64` rewrite through this lemma, and every downstream theorem stays unchanged.

**Tech Stack:** Rust 1.88 (`no_std`, `forbid(unsafe_code)`), Charon/Aeneas extraction (`scripts/regenerate-model`), Lean 4 v4.31.0 + Aeneas backend, macOS `llvm-objdump`/`nm`/`sample`, Python 3 scripts.

**Spec:** This plan's own **Audit basis** section below. There is no separate spec file. The 2026-10-14 performance audit is the source, and its prototypes lived in a session scratchpad, so the figures it relies on are copied here.

### Audit basis (evidence this plan argues from)

Measured on Apple M5, rustc 1.88.0, opt-level 3, overflow checks, no LTO. The metric is thread CPU time, with 15 rotating repeats and paired ratios against today's `decode_u64`. Two runs per variant are shown.

| Variant (prototype) | short 80/15/5 | length-1 | random length 1–10 | full-width | large random-length |
|---|---:|---:|---:|---:|---:|
| fast2 + cold verbatim loop (**this plan**) | −81% / −81% | −49% / −50% | −9% / −15% | −18% / −24% | −6% / −9% |
| verbatim loop, `#[inline(always)]` | −78% / −78% | −29% / −28% | −52% / −55% | −45% / −46% | −14% / −17% |
| integer-encoding 4.1.0 (peer) | −82% / −81% | −51% / −47% | −51% / −53% | −44% / −46% | −21% / −20% |

- Cause evidence: in one prototype build, LLVM declined to inline a `#[inline]` copy of the same loop, and the copy then ran as fast as today's version. When LLVM did inline it, it was 50–82% faster. A bare `#[inline]` hint is therefore unreliable, hence the codegen gate in Task 1.
- `decode_i64` with fast2 + cold: −84% on short 80/15/5, −35% on full-width. In current code `zigzag_u64_to_i64` (`const fn`, no `#[inline]`) is also an out-of-line call.
- Rejected in the audit: `core::arch` intrinsics need `unsafe` on 1.88 (E0133). Pure SWAR decode regresses lengths 1–8 because of a data dependency through `consumed`.
- Fast-path footprint in the measured harness: 82 instructions per batch loop, versus 54 with today's call and 156 with the fully inlined loop.

## Global Constraints

- Rust toolchain `1.88.0` (rust-toolchain.toml), MSRV `1.88`, edition 2021.
- Library keeps `#![no_std]` and `#![forbid(unsafe_code)]`, and gains no runtime dependencies.
- Public API signatures stay unchanged. For every input slice and both policies, `value`, `consumed`, `canonical`, error `kind` and error `consumed` stay identical.
- `decode_u32`, `transition`, the streaming decoders and all encoders are out of scope. Their behaviour and generated Lean definitions must not change; line-number comments may change.
- Never hand-edit `lean/Bited/Generated/*.lean`. Regenerate with `python3 scripts/regenerate-model`.
- Lean proofs may use only the axioms `propext`, `Quot.sound` and `Classical.choice` (`verification/axioms-allowlist.json`). No `sorry`, no `bv_decide`, no `native_decide`.
- Cargo commands use `--locked --offline`.
- Performance comparisons use matched settings: unset `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS`, opt-level 3, overflow checks on, no LTO, default target CPU.
- Work on branch `varint-zigzag-b7e40204`. Do not touch the untracked `site/`.

## Review Focus

1. Empty input must return `Truncated` with consumed 0, and `[0x80]` must return `Truncated` with consumed 1. The fast path must not index past `len`. Pinned in Task 2 (`fast_path_edge_contracts`).
2. `[0x80, 0x00]` must return `NonCanonical`/2 under `Canonical` and `Ok{0, 2, canonical: false}` under `BoundedNonCanonical`. Pinned in Task 2.
3. Bytes after a one- or two-byte terminator must be ignored (prefix decoding). Pinned exhaustively in Task 2 (`two_byte_heads_ignore_every_suffix`).
4. LLVM may silently decline to inline, which would return downstream speed to today's level while every test still passes. Pinned by `scripts/check-decoder-inlining` (Task 1) and wired into `scripts/compare-performance` (Task 5).
5. Signed and exact wrappers must keep their exact results through the new path: `decode_i64([0x03]) = -2`, `decode_u64_exact([0x01, 0x00]) = TrailingBytes`/1. Pinned in Task 2. The `riscv32imac` and `wasm32-wasip1` builds are covered in Tasks 3 and 6.

## File Structure

| File | Change | Responsibility |
|---|---|---|
| `src/decode.rs` | Modify | `decode_u64` inline fast path; new private `decode_u64_scan` holding the verbatim loop |
| `src/api.rs` | Modify | `#[inline]` on the decode wrappers (`decode_i32`, `decode_i64`, `exact`, four `*_exact`) |
| `src/zigzag.rs` | Modify | `#[inline]` on the four ZigZag `const fn`s |
| `tests/properties.rs` | Modify | Exhaustive two-byte-head-with-suffix and pinned edge-contract tests |
| `verification/performance/src/bin/inline-probe.rs` | Create | Downstream loop whose machine code the gate inspects |
| `scripts/check-decoder-inlining` | Create | Codegen gate: fails if public `decode_u64` is called out of line |
| `lean/Bited/Generated/{Funs,Types}.lean` | Regenerate | Extracted model |
| `lean/Bited/Refinement/DecodeFastPath.lean` | Create | `decode_u64_scan_loop_unfold`, `decode_u64_eq_scan` |
| `lean/Bited/Refinement/{Decode,DecodeValue,DecodeCorrespondence,DecodeArithmetic,DecodeDecision}.lean` | Modify | Rename loop identifiers; rewrite through `decode_u64_eq_scan` |
| `verification/performance/baseline/**` | Modify | "Previous" snapshot refreshed to source `5f27413` |
| `verification/performance/src/main.rs` | Modify | Three random-length datasets |
| `scripts/summarize-comparison` | Create | Paired Verified/Previous ratios and the adoption rule |
| `scripts/compare-performance` | Modify | Run the inlining gate first |
| `verification/performance/{RESULTS.md,results.json,README.md}` | Modify/rename | New comparison; old one archived |
| `docs/optimization.md`, `docs/benchmarks.md`, `CHANGELOG.md` | Modify | Evidence, resource table, release note |

---

### Task 1: Codegen gate for decoder inlining

**Files:**
- Create: `verification/performance/src/bin/inline-probe.rs`
- Create: `scripts/check-decoder-inlining`

**Interfaces:**
- Consumes: public `bited::decode_u64`, `bited::DecodePolicy`.
- Produces: the executable `scripts/check-decoder-inlining`, which exits 0 only if the probe loop has no `bl` to `bited::decode::decode_u64` and at least one `bl` to `bited::decode::decode_u64_scan`. Later tasks run it by this exact path.

- [ ] **Step 1: Write the probe binary**

`verification/performance/src/bin/inline-probe.rs`:

```rust
//! Codegen probe: the public u64 decoder fast path must inline into a downstream loop.
use bited::{decode_u64, DecodePolicy};
use std::hint::black_box;

#[inline(never)]
fn probe_decode_u64(bytes: &[u8]) -> u64 {
    let mut offset = 0;
    let mut sum = 0u64;
    while offset < bytes.len() {
        let decoded = decode_u64(black_box(&bytes[offset..]), DecodePolicy::Canonical).unwrap();
        sum = sum.wrapping_add(decoded.value);
        offset += decoded.consumed;
    }
    sum
}

fn main() {
    // One-, two- and ten-byte values so both the fast path and the scan are reachable.
    let mut bytes = vec![0x01, 0x81, 0x01];
    bytes.extend_from_slice(&[0xff; 9]);
    bytes.push(0x01);
    println!("{}", probe_decode_u64(black_box(&bytes)));
}
```

- [ ] **Step 2: Write the gate script**

`scripts/check-decoder-inlining`:

```python
#!/usr/bin/env python3
"""Fail unless public decode_u64 inlines into a downstream loop (aarch64 macOS codegen gate)."""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / 'verification/performance'
subprocess.run(['cargo', 'build', '--manifest-path', str(PACKAGE / 'Cargo.toml'), '--release',
                '--locked', '--offline', '--bin', 'inline-probe'], cwd=ROOT, check=True)
binary = PACKAGE / 'target/release/inline-probe'
symbols = [line.split()[-1] for line in subprocess.check_output(['nm', str(binary)], text=True).splitlines()
           if '16probe_decode_u64' in line]
if len(symbols) != 1:
    raise SystemExit(f'FAIL: expected exactly one probe symbol, found {symbols}')
assembly = subprocess.check_output(['xcrun', 'llvm-objdump', '-d', '--no-show-raw-insn',
                                    f'--disassemble-symbols={symbols[0]}', str(binary)], text=True)
calls = sorted(set(re.findall(r'\bbl\s+\S+\s+<([^>]+)>', assembly)))
print('calls from probe:', calls)
if any('5bited6decode10decode_u6417h' in c for c in calls):
    raise SystemExit('FAIL: public bited::decode_u64 is called out of line')
if not any('5bited6decode15decode_u64_scan17h' in c for c in calls):
    raise SystemExit('FAIL: probe never reaches decode_u64_scan; probe optimized away or scan renamed')
print('PASS: decode_u64 fast path inlined; decode_u64_scan stays out of line')
```

Run: `chmod +x scripts/check-decoder-inlining`

- [ ] **Step 3: Run the gate to verify it fails on current code**

Run: `./scripts/check-decoder-inlining`
Expected: exit 1 with `FAIL: public bited::decode_u64 is called out of line`, and the printed calls include `__ZN5bited6decode10decode_u6417h…E`.

- [ ] **Step 4: Commit**

```bash
git add verification/performance/src/bin/inline-probe.rs scripts/check-decoder-inlining
git commit -m "Add codegen gate for public u64 decoder inlining"
```

---

### Task 2: Pin fast-path contracts with tests

These are characterization tests. They must **pass on today's code** and keep passing after Task 3. They guard behaviour, not speed.

**Files:**
- Modify: `tests/properties.rs` (append after `exhaustive_zero_one_two_byte_inputs`, around line 92)

**Interfaces:**
- Consumes: existing test helpers `compare(input: &[u8])` and `oracle`/`oracle_width` in `tests/properties.rs` (an independent list/u128 oracle that also checks `decode_u32` and both streaming decoders), and the public `decode_u64`, `decode_u64_exact`, `decode_i64`, `Decoded`, `DecodeError`, `DecodeErrorKind`, `DecodePolicy`.
- Produces: tests `two_byte_heads_ignore_every_suffix` and `fast_path_edge_contracts`.

- [ ] **Step 1: Write the tests**

Append to `tests/properties.rs`:

```rust
#[test]
fn two_byte_heads_ignore_every_suffix() {
    let suffixes: [&[u8]; 5] = [&[], &[0x00], &[0x80], &[0xff, 0x01], &[0x80; 9]];
    for a in 0..=255u8 {
        for b in 0..=255u8 {
            for suffix in suffixes {
                let mut input = vec![a, b];
                input.extend_from_slice(suffix);
                compare(&input);
            }
        }
    }
}

#[test]
fn fast_path_edge_contracts() {
    use DecodePolicy::{BoundedNonCanonical, Canonical};
    let err = |kind, consumed| Err(DecodeError { kind, consumed });
    let ok = |value, consumed, canonical| Ok(Decoded { value, consumed, canonical });
    assert_eq!(decode_u64(&[], Canonical), err(DecodeErrorKind::Truncated, 0));
    assert_eq!(decode_u64(&[0x80], Canonical), err(DecodeErrorKind::Truncated, 1));
    assert_eq!(decode_u64(&[0x80, 0x00], Canonical), err(DecodeErrorKind::NonCanonical, 2));
    assert_eq!(decode_u64(&[0x80, 0x00], BoundedNonCanonical), ok(0, 2, false));
    assert_eq!(decode_u64(&[0x05, 0xff, 0xff], Canonical), ok(5, 1, true));
    assert_eq!(decode_u64(&[0xff, 0x7f, 0x80], Canonical), ok(16383, 2, true));
    assert_eq!(
        decode_u64_exact(&[0x01, 0x00], Canonical),
        err(DecodeErrorKind::TrailingBytes, 1)
    );
    assert_eq!(
        decode_i64(&[0x03], Canonical),
        Ok(Decoded { value: -2, consumed: 1, canonical: true })
    );
    assert_eq!(
        decode_i64(&[0x80, 0x01], Canonical),
        Ok(Decoded { value: 64, consumed: 2, canonical: true })
    );
}
```

- [ ] **Step 2: Run the tests against today's code**

Run: `cargo test --locked --offline --test properties -- two_byte_heads_ignore_every_suffix fast_path_edge_contracts`
Expected: `2 passed`. A failure here means the expectation is wrong, not the code: fix the test against the oracle, never the library.

- [ ] **Step 3: Format, lint, commit**

```bash
cargo fmt
cargo clippy --locked --offline --all-targets -- -D warnings
git add tests/properties.rs
git commit -m "Pin one- and two-byte decode contracts before fast-path split"
```

---

### Task 3: Split `decode_u64` into an inline fast path and a cold scan

After this task, Rust tests and the codegen gate pass, but `lake build` fails until Task 4. Do not run release scripts in between.

**Files:**
- Modify: `src/decode.rs:46-98` (the `decode_u64` item)
- Modify: `src/api.rs` (decode wrappers and `exact`)
- Modify: `src/zigzag.rs` (all four functions)
- Regenerate: `lean/Bited/Generated/Funs.lean`, `lean/Bited/Generated/Types.lean` (the script also writes the git-ignored `verification/reports/extraction.json`)

**Interfaces:**
- Consumes: the Task 1 gate `scripts/check-decoder-inlining` and the Task 2 tests.
- Produces: public `pub fn decode_u64(input: &[u8], policy: DecodePolicy) -> Result<Decoded<u64>, DecodeError>` (same signature) and private `fn decode_u64_scan(input: &[u8], policy: DecodePolicy) -> Result<Decoded<u64>, DecodeError>`. Extracted Lean names that Task 4 relies on: `Generated.decode.decode_u64`, `Generated.decode.decode_u64_scan`, `Generated.decode.decode_u64_scan_loop`, `Generated.decode.decode_u64_scan_loop.body`.

- [ ] **Step 1: Replace the `decode_u64` item in `src/decode.rs`**

Replace the whole item, from its doc comment `/// Decode one \`u64\` prefix.` through the closing `}` before `/// One scalar transition.`, with:

```rust
/// Decode one `u64` prefix. Bytes after its terminator are ignored.
///
/// Processes at most ten bytes. An invalid tenth payload is rejected before
/// shifting it; no eleventh byte is needed to detect overflow or excessive length.
#[inline]
pub fn decode_u64(input: &[u8], policy: DecodePolicy) -> Result<Decoded<u64>, DecodeError> {
    // Inline only one- and two-byte successes, computed exactly as the scan's
    // first iterations do; every other input, including every error, is scanned.
    let len = input.len();
    if len != 0 {
        let b0 = input[0];
        let p0 = b0 & 0x7f;
        if b0 & 0x80 == 0 {
            return Ok(Decoded {
                value: p0 as u64,
                consumed: 1,
                canonical: true,
            });
        }
        if len != 1 {
            let b1 = input[1];
            let p1 = b1 & 0x7f;
            if b1 & 0x80 == 0 && (p1 != 0 || policy == DecodePolicy::BoundedNonCanonical) {
                return Ok(Decoded {
                    value: (p0 as u64) | ((p1 as u64) << 7usize),
                    consumed: 2,
                    canonical: p1 != 0,
                });
            }
        }
    }
    decode_u64_scan(input, policy)
}

// The complete prefix decoder, kept out of line so callers inline only the fast path.
#[cold]
#[inline(never)]
fn decode_u64_scan(input: &[u8], policy: DecodePolicy) -> Result<Decoded<u64>, DecodeError> {
    let mut acc = 0u64;
    let mut i = 0usize;
    while i < 10 {
        if i == input.len() {
            return Err(DecodeError {
                kind: DecodeErrorKind::Truncated,
                consumed: i,
            });
        }
        let byte = input[i];
        let p = byte & 0x7f;
        let continuation = byte & 0x80 != 0;
        if i == 9 {
            if p > 1 {
                return Err(DecodeError {
                    kind: DecodeErrorKind::Overflow,
                    consumed: i + 1,
                });
            }
            if continuation {
                return Err(DecodeError {
                    kind: DecodeErrorKind::TooLong,
                    consumed: i + 1,
                });
            }
        }
        acc |= (p as u64) << (7 * i);
        if !continuation {
            let canonical = i == 0 || p != 0;
            if policy == DecodePolicy::Canonical && !canonical {
                return Err(DecodeError {
                    kind: DecodeErrorKind::NonCanonical,
                    consumed: i + 1,
                });
            }
            return Ok(Decoded {
                value: acc,
                consumed: i + 1,
                canonical,
            });
        }
        i += 1;
    }
    // The tenth byte always terminates or returns an error above.
    Err(DecodeError {
        kind: DecodeErrorKind::TooLong,
        consumed: i,
    })
}
```

The scan body must be byte-for-byte the former body: check with `git diff -w src/decode.rs`. The diff should show only the new wrapper and the changed function header.

- [ ] **Step 2: Add `#[inline]` to the decode wrappers and ZigZag**

In `src/api.rs`, put `#[inline]` on the line directly above each of: `pub fn decode_i32`, `pub fn decode_i64`, `fn exact<T>`, `pub fn decode_u32_exact`, `pub fn decode_u64_exact`, `pub fn decode_i32_exact`, `pub fn decode_i64_exact`. Where a doc comment precedes the function, put the attribute after the doc comment, matching `src/encode.rs` (`/// … \n#[inline]\npub const fn encoded_len_u64`).

In `src/zigzag.rs`, put `#[inline]` directly above each `pub const fn` (four functions), after their doc comments.

- [ ] **Step 3: Run Rust tests and lints**

```bash
cargo fmt --check
cargo clippy --locked --offline --all-targets -- -D warnings
cargo test --locked --offline
cargo test --release --locked --offline
cargo check --locked --offline --lib --target riscv32imac-unknown-none-elf
```
Expected: all pass, including `two_byte_heads_ignore_every_suffix` and `fast_path_edge_contracts`.

- [ ] **Step 4: Run the codegen gate**

Run: `./scripts/check-decoder-inlining`
Expected: `PASS: decode_u64 fast path inlined; decode_u64_scan stays out of line`.

If it prints `FAIL: public bited::decode_u64 is called out of line`, this decision is already made: change `#[inline]` on `decode_u64` (only) to `#[inline(always)]`, rerun Steps 3–4, and state this in the commit message and in Task 6's `docs/optimization.md` text. Do not change anything else to make the gate pass.

- [ ] **Step 5: Run the fuzzer**

Run: `./scripts/fuzz`
Expected: completes the configured 200000 runs with no crash artifact.

- [ ] **Step 6: Regenerate the extracted Lean model**

Run: `python3 scripts/regenerate-model`
Expected: success. `git diff --stat lean/Bited/Generated` shows `Funs.lean` changed. Then check the change:
- `git diff lean/Bited/Generated/Funs.lean | grep '^[-+]def'` lists only `decode.decode_u64`, plus the new `decode.decode_u64_scan`, `decode.decode_u64_scan_loop` and `decode.decode_u64_scan_loop.body`, plus the removed `decode.decode_u64_loop*`.
- Changes for zigzag, api, `decode_u32`, `transition` and stream functions are limited to `Source: … lines` comments. If any other definition changed, stop and report it, because that would break a Global Constraint.

- [ ] **Step 7: Commit**

```bash
git add src/decode.rs src/api.rs src/zigzag.rs lean/Bited/Generated
git commit -m "Inline one- and two-byte u64 decode; keep verified scan out of line

Lean refinement is repaired in the next commit."
```

---

### Task 4: Restore the Lean refinement through one equivalence lemma

**Files:**
- Create: `lean/Bited/Refinement/DecodeFastPath.lean`
- Modify: `lean/Bited/Refinement/Decode.lean` (import; `decode_u64_total` at line ~43)
- Modify: `lean/Bited/Refinement/DecodeValue.lean` (`decode_u64_value`, line ~42)
- Modify: `lean/Bited/Refinement/DecodeCorrespondence.lean` (`decode_u64_refines`, line ~103)
- Modify (identifier rename only): every non-generated Lean file that mentions `Generated.decode.decode_u64_loop` (today `Decode.lean`, `DecodeArithmetic.lean`, `DecodeValue.lean`, `DecodeDecision.lean`, `DecodeCorrespondence.lean`)

**Interfaces:**
- Consumes: the Task 3 extracted names `Generated.decode.decode_u64`, `Generated.decode.decode_u64_scan`, `Generated.decode.decode_u64_scan_loop`, `Generated.decode.decode_u64_scan_loop.body`.
- Produces: `theorem Bited.Refinement.decode_u64_scan_loop_unfold` and `theorem Bited.Refinement.decode_u64_eq_scan (input : Slice U8) (policy : Generated.decode.DecodePolicy) : Generated.decode.decode_u64 input policy = Generated.decode.decode_u64_scan input policy`. Every existing public theorem keeps its name and statement: `decode_u64_total`, `decode_u64_value`, `decode_u64_refines` and everything downstream.

- [ ] **Step 1: Confirm the expected breakage**

Run: `lake build 2>&1 | grep -E "error" | head`
Expected: errors such as `unknown constant 'Bited.Generated.decode.decode_u64_loop.body'` in `Refinement/Decode.lean`.

- [ ] **Step 2: Rename the loop identifiers mechanically**

```bash
grep -rl 'Generated\.decode\.decode_u64_loop' lean/Bited --include='*.lean' \
  | grep -v '/Generated/' \
  | xargs sed -i '' 's/Generated\.decode\.decode_u64_loop/Generated.decode.decode_u64_scan_loop/g'
```
Body-level lemma names (for example `decode_u64_body_total`) keep their names, since they describe the same loop body.

- [ ] **Step 3: Write the equivalence lemma**

`lean/Bited/Refinement/DecodeFastPath.lean`:

```lean
import Bited.Generated.Funs

namespace Bited.Refinement
open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.ControlFlow

/-- One unrolling of the extracted scan loop. -/
theorem decode_u64_scan_loop_unfold (input : Slice U8)
    (policy : Generated.decode.DecodePolicy) (acc : U64) (i : Usize) :
    Generated.decode.decode_u64_scan_loop input policy acc i =
      (do
        let r ← Generated.decode.decode_u64_scan_loop.body input policy acc i
        match r with
        | .cont s => Generated.decode.decode_u64_scan_loop input policy s.1 s.2
        | .done x => ok x) := by
  unfold Generated.decode.decode_u64_scan_loop
  rw [loop]
  rfl

/-- The inline one/two-byte fast path returns exactly what the shared scan
    returns, for every slice and both policies; the scan carries all proofs. -/
theorem decode_u64_eq_scan (input : Slice U8) (policy : Generated.decode.DecodePolicy) :
    Generated.decode.decode_u64 input policy =
      Generated.decode.decode_u64_scan input policy := by
  unfold Generated.decode.decode_u64 Generated.decode.decode_u64_scan
  cases policy <;>
  split_ifs <;>
  first
    | rfl
    | (rw [decode_u64_scan_loop_unfold]
       simp_all [Generated.decode.decode_u64_scan_loop.body]
       try (rw [decode_u64_scan_loop_unfold]
            simp_all [Generated.decode.decode_u64_scan_loop.body]))
```

Proof obligations, branch by branch, so you know what each goal must reduce to:
- **`len = 0`, or a fall-through branch:** both sides are literally `decode_u64_scan …`, so `rfl` closes the goal.
- **One-byte branch (`b0 &&& 128 = 0`):** one unrolling at `i = 0`. The `i = len` check is false because `len ≠ 0`, and `i = 9` is false. The value side needs `0 ||| (x <<< 0) = x`, and `canonical` is true because `i = 0`. The result is `done (Ok {p0, 1, true})`.
- **Two-byte branch:** two unrollings. At `i = 0` the loop continues because `b0 &&& 128 ≠ 0`. At `i = 1` the `i = len` check is false because `len ≠ 1`. The value is `(0 ||| p0 <<< 0) ||| (p1 <<< 7)`. The policy split reproduces the fast-path guard after `cases policy`.

If `simp_all` leaves goals about `x <<< 0#usize`, `0#u64 ||| x`, `7#usize * 0#usize` or `7#usize * 1#usize`, prove small local helper lemmas in this file. Prove them at the `.val`/`.bv` level with `simp` and `scalar_tac` or `omega`, following the style of `Refinement/DecodeArithmetic.lean`, and add them to the `simp_all` set. Never use `bv_decide` or `native_decide`.

**Time-box: 3 hours.** If `decode_u64_eq_scan` does not close by then, use this fallback, which leaves every downstream theorem untouched. Delete `decode_u64_eq_scan`. Instead, prove each of the three top-level theorems (Step 4) directly on `Generated.decode.decode_u64`: `unfold Generated.decode.decode_u64; split_ifs`. Discharge the scan branches with the existing loop proof (now about `decode_u64_scan_loop`), and discharge each fast-path branch by unfolding the reference: `simp [Reference.decode, Reference.decodeAux]` for refines, `wirePrefix` for value, `omega` for total.

- [ ] **Step 4: Rewrite the three top-level theorems through the lemma**

Add `import Bited.Refinement.DecodeFastPath` at the top of `lean/Bited/Refinement/Decode.lean` (first in the chain `Decode → DecodeArithmetic → DecodeValue → DecodeDecision → DecodeCorrespondence`).

After Step 2, each of `decode_u64_total` (`Decode.lean`), `decode_u64_value` (`DecodeValue.lean`) and `decode_u64_refines` (`DecodeCorrespondence.lean`) contains the line

```lean
  unfold Generated.decode.decode_u64 Generated.decode.decode_u64_scan_loop
```

Replace it in all three with:

```lean
  rw [decode_u64_eq_scan]
  unfold Generated.decode.decode_u64_scan Generated.decode.decode_u64_scan_loop
```

The rest of each proof (`apply loop.spec_decr_nat …`) stays unchanged.

- [ ] **Step 5: Build until green**

Run: `lake build`
Expected: `Build completed successfully` with no `sorry` warnings.

- [ ] **Step 6: Run proof-closure and drift checks**

```bash
python3 scripts/check-proof-closure
python3 scripts/check-stored-proofs
python3 scripts/regenerate-model --check
grep -rn "sorry\|bv_decide\|native_decide" lean/Bited/Refinement/DecodeFastPath.lean
```
Expected: the three scripts succeed. The audit lists `decode_u64_eq_scan` with only allowed axioms. `grep` prints nothing.

- [ ] **Step 7: Commit**

```bash
git add lean/Bited/Refinement
git commit -m "Prove decode_u64 fast path equals the verified scan"
```

---

### Task 5: Matched performance evidence and the adoption decision

**Files:**
- Modify: `verification/performance/baseline/src/*.rs`, `verification/performance/baseline/provenance.json`
- Modify: `verification/performance/src/main.rs` (datasets, after `large-full-width`)
- Create: `scripts/summarize-comparison`
- Modify: `scripts/compare-performance` (gate call)
- Rename: `verification/performance/results.json` → `results-bounded-capacity.json`, `RESULTS.md` → `RESULTS-bounded-capacity.md`
- Create: new `verification/performance/results.json`, `verification/performance/RESULTS.md`
- Modify: `verification/performance/README.md` (lines 11 and 94, dataset list)

**Interfaces:**
- Consumes: `verification/reports/comparison.json` written by `scripts/compare-performance`, schema `varint-comparison/0.1`. Each result has `dataset`, `operation` (`encode`/`decode`), `implementation` (`Verified`/`Previous`/`Leb128`/`IntegerEncoding`) and `thread_cpu_ns_per_value_samples` (15 values; index r is repeat r for every implementation, so the samples pair up).
- Produces: `scripts/summarize-comparison`, which prints a Markdown table and exits 0 only if the adoption rule holds.

- [ ] **Step 1: Refresh the "Previous" snapshot to pre-change source `5f27413`**

```bash
for f in api decode encode lib stream zigzag; do
  git show 5f27413:src/$f.rs > verification/performance/baseline/src/$f.rs
done
python3 - <<'EOF'
import hashlib, json, pathlib
base = pathlib.Path('verification/performance/baseline')
names = ['api', 'decode', 'encode', 'lib', 'stream', 'zigzag']
json_out = {"commit": "5f27413dc1d7da1c7e56078a6eefd7d917894c7e",
            "source_sha256": {f"src/{n}.rs": hashlib.sha256((base / f"src/{n}.rs").read_bytes()).hexdigest()
                              for n in names}}
(base / 'provenance.json').write_text(json.dumps(json_out, indent=2) + '\n')
EOF
```

- [ ] **Step 2: Add the random-length datasets the audit showed matter**

In `verification/performance/src/main.rs`, add this helper next to `fn random`:

```rust
fn of_length(s: &mut u64, length: u32) -> u64 {
    let low = if length == 1 { 0 } else { 1u64 << (7 * (length - 1)) };
    let high = if length == 10 { u64::MAX } else { (1u64 << (7 * length)) - 1 };
    low + random(s) % (high - low + 1)
}
```

Directly after the existing `datasets.push(("large-full-width".into(), …));`, which keeps every earlier dataset's RNG stream unchanged, add:

```rust
    datasets.push((
        "random-length-1-10".into(),
        (0..N)
            .map(|_| {
                let length = (random(&mut s) % 10 + 1) as u32;
                of_length(&mut s, length)
            })
            .collect(),
    ));
    datasets.push((
        "random-length-1-3".into(),
        (0..N)
            .map(|_| {
                let length = (random(&mut s) % 3 + 1) as u32;
                of_length(&mut s, length)
            })
            .collect(),
    ));
    datasets.push((
        "large-random-length".into(),
        (0..2_097_152)
            .map(|_| {
                let length = (random(&mut s) % 10 + 1) as u32;
                of_length(&mut s, length)
            })
            .collect(),
    ));
```

Update the dataset sentence in `verification/performance/README.md` ("The timed comparison covers …") so it adds: random lengths 1–10 and 1–3, and a large random-length traversal.

- [ ] **Step 3: Write the summarizer with the adoption rule**

`scripts/summarize-comparison`:

```python
#!/usr/bin/env python3
"""Paired Verified/Previous thread-CPU ratios from comparison.json and the adoption rule."""
from collections import defaultdict
import json
from pathlib import Path
import statistics

ROOT = Path(__file__).resolve().parent.parent
report = json.loads((ROOT / 'verification/reports/comparison.json').read_text())
rows = defaultdict(dict)
for r in report['results']:
    rows[(r['dataset'], r['operation'])][r['implementation']] = r['thread_cpu_ns_per_value_samples']
T = 2.145  # t(14), two-sided 95%
failures = []
print('| Dataset | Operation | Previous ns | Verified ns | Paired change | Approx. 95% interval |')
print('|---|---|---:|---:|---:|---:|')
for (dataset, operation), s in rows.items():
    ratios = [v / p for v, p in zip(s['Verified'], s['Previous'], strict=True)]
    mean = statistics.mean(ratios)
    half = T * statistics.stdev(ratios) / len(ratios) ** 0.5
    low, high = (mean - half - 1) * 100, (mean + half - 1) * 100
    print(f"| {dataset} | {operation} | {statistics.mean(s['Previous']):.3f} | "
          f"{statistics.mean(s['Verified']):.3f} | {(mean - 1) * 100:+.1f}% | {low:+.1f}% to {high:+.1f}% |")
    if low > 5.0:
        failures.append(f'{dataset} {operation} regresses: {low:+.1f}% to {high:+.1f}%')
    if (dataset, operation) == ('short-80-15-5', 'decode') and high > -50.0:
        failures.append(f'short-80-15-5 decode gain below 50%: {low:+.1f}% to {high:+.1f}%')
if failures:
    raise SystemExit('ADOPTION RULE FAILED:\n' + '\n'.join(failures))
print('\nADOPTION RULE PASSED')
```

Run: `chmod +x scripts/summarize-comparison`

**The adoption rule, fixed now:** adopt the change only if (a) the short-80-15-5 decode interval lies wholly at or below −50%, and (b) no dataset/operation pair has an interval whose lower bound is above +5%, meaning no clear regression beyond 5%.

- [ ] **Step 4: Run the inlining gate inside the comparison script**

In `scripts/compare-performance`, directly after the `RUSTFLAGS` environment check loop and before `load_before = os.getloadavg()`, insert:

```python
subprocess.run([str(ROOT / 'scripts/check-decoder-inlining')], cwd=ROOT, check=True)
```

- [ ] **Step 5: Archive the previous comparison and measure**

```bash
git mv verification/performance/results.json verification/performance/results-bounded-capacity.json
git mv verification/performance/RESULTS.md verification/performance/RESULTS-bounded-capacity.md
```
In `docs/optimization.md:20` change the link `../verification/performance/RESULTS.md` to `../verification/performance/RESULTS-bounded-capacity.md`. In `verification/performance/README.md:11` add `results-bounded-capacity.json` / `RESULTS-bounded-capacity.md` to the list of kept snapshots.

Close heavy applications, then run, with nothing else in parallel:

```bash
./scripts/compare-performance
./scripts/summarize-comparison | tee /tmp/decoder-fastpath-summary.md
```
Expected: the gate prints `PASS …`, sampling completes, and the summarizer ends with `ADOPTION RULE PASSED`.

**If the rule fails:** do not adopt. Revert Tasks 3–4 (`git revert` of their two commits). Write `verification/performance/RESULTS.md` as a rejection record containing the table and the failing lines, keep the Task 1 gate and the Task 2 tests, and skip the CHANGELOG entry in Task 6. A rejected result is still a reportable outcome.

- [ ] **Step 6: Write the result record**

```bash
cp verification/reports/comparison.json verification/performance/results.json
```
Write a new `verification/performance/RESULTS.md` with: a title "Decoder fast-path comparison"; the commit, CPU, rustc and flags taken from `results.json`; the summarizer table verbatim; one paragraph stating the adoption rule and its outcome; one paragraph of limits. The limits are: Apple M5 only; shared-host CPU time; the u64 harness maps ZigZag outside timing, so the signed-wrapper gain (−84% in the audit) is not re-measured here; x86 and RISC-V are not timed.

- [ ] **Step 7: Commit**

```bash
git add verification/performance scripts/summarize-comparison scripts/compare-performance docs/optimization.md
git commit -m "Measure inline decoder fast path against pre-change source"
```

---

### Task 6: Full release verification and documentation

**Files:**
- Modify: `docs/optimization.md` (new top section), `docs/benchmarks.md` (resource table), `CHANGELOG.md`
- Regenerated by scripts (git-ignored, not committed): `verification/reports/*`

**Interfaces:**
- Consumes: Task 5 `RESULTS.md` numbers; `verification/reports/code-size-*.log` and `benchmark.json` from `scripts/verify`.
- Produces: a branch that passes `scripts/verify`.

- [ ] **Step 1: Run the complete verification workflow**

Run: `./scripts/verify`
Expected: it finishes without error. This covers format, clippy, debug and release tests, the `riscv32imac` no_std check, wasm32-wasip1 tests under wasmtime, `lake build`, the Lean package, proof closure and the benchmark report.

- [ ] **Step 2: Update the resource table**

In `docs/benchmarks.md`, replace the three rows of the "Object code section bytes | Decoder state bytes | Largest observed library static call path" table with the values `scripts/verify` just wrote to `verification/reports/code-size-aarch64-apple-darwin.log`, `code-size-wasm32-wasip1.log` and `code-size-riscv32imac-unknown-none-elf.log`, and the static call path figures from `verification/reports/benchmark.json`. Add one sentence: library object size no longer reflects the inlined fast path, which now lives in callers.

- [ ] **Step 3: Document the optimization**

Insert a new first section into `docs/optimization.md`:

```markdown
# Inline u64 decoder fast path

`decode_u64` now inlines one- and two-byte successes into callers and delegates
every other input, including every error, to the unchanged verified scan, kept
out of line as a cold function. The fast path computes exactly the scan's first
one or two iterations; Lean proves `decode_u64_eq_scan`, so every existing
refinement, totality, value and resource theorem carries over unchanged.
Decode wrappers and ZigZag mappings are now `#[inline]`.

The audit found the per-value call boundary, not the loop, dominating short
decodes: a byte-for-byte copy of the loop was 50–82% faster when inlined and no
faster when LLVM declined to inline it. `scripts/check-decoder-inlining` therefore
inspects downstream machine code and fails if the public decoder is called out
of line. Hardware intrinsics were rejected: on Rust 1.88 `core::arch` calls need
`unsafe` even with the feature statically enabled. Word-at-a-time decoding was
rejected as the main path because it regresses lengths 1–8.
```

Follow it with the Task 5 table (copied from `RESULTS.md`) and a link `[comparison](../verification/performance/RESULTS.md)`. If Task 3 Step 4 switched to `#[inline(always)]`, say so here and why.

- [ ] **Step 4: Add the release note**

Insert directly under `# Changelog` in `CHANGELOG.md`:

```markdown
## Unreleased

- `decode_u64` inlines one- and two-byte successes and keeps the verified scan
  out of line; results are unchanged for every input and policy, proved in Lean
  (`decode_u64_eq_scan`). Decode wrappers and ZigZag mappings are `#[inline]`.
  On the recorded Apple M5 comparison, short-weighted decoding is about <X>% faster;
  see `verification/performance/RESULTS.md` for every dataset and its interval.
```

Replace `<X>` with the short-80-15-5 decode paired change from `RESULTS.md`, rounded to an integer.

- [ ] **Step 5: Final check and commit**

```bash
git status --short   # expect only intended files plus the untracked site/
./scripts/check-decoder-inlining
git add docs CHANGELOG.md
git commit -m "Document inline decoder fast path and refresh release evidence"
```
