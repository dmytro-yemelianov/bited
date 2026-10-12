"""Render kernel-checked Lean examples from the fixtures also read by Rust tests."""
from pathlib import Path
import re

HEADER = "-- Generated from conformance/apply.tsv by tools/fixtures.py."


def cases(root: Path):
    for line in (root / "conformance/apply.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, source, literals, ops, cap, expected, target = line.split()

        def data(value):
            return [] if value == "-" else list(bytes.fromhex(value))

        op_list = [op.split(":") for op in ([] if ops == "-" else ops.split(","))]
        yield name, data(source), data(literals), op_list, int(cap), expected, data(target)


def render(root: Path) -> str:
    lines = [HEADER, "import VerifiedDiff.Spec.Patch", "", "namespace VerifiedDiff.Fixtures", ""]
    for name, src, lit, ops, cap, expected, tgt in cases(root):
        op_list = []
        for parts in ops:
            ctor = {"K": "keep", "D": "delete", "I": "insert"}[parts[0]]
            op_list.append(".{} {}".format(ctor, " ".join(parts[1:])))
        expr = f"Spec.apply ({src} : List Nat) {lit} [{', '.join(op_list)}] (List.replicate {cap} 204)"
        if expected == "ok":
            final = tgt + [204] * (cap - len(tgt))
            lines.append(f"theorem {name}_outcome : {expr} = (.ok {len(tgt)}, {final}) := by decide")
            lines.append(f"theorem {name}_valid : Spec.ProgramValid ({src} : List Nat) {lit} [{', '.join(op_list)}] {tgt} := by\n  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning{', Spec.toEdit' if op_list else ''}]")
            lines.append(f"theorem {name}_capacity : ({tgt} : List Nat).length ≤ {cap} := by decide")
        else:
            lines.append(f"theorem {name}_outcome : ({expr}).1 = .error .{expected} := by decide")
        lines.append("")
    return "\n".join(lines) + "end VerifiedDiff.Fixtures\n"


def render_public(root: Path) -> str:
    """Apply the public success theorem to concrete Rust-model values, so its
    admission and capacity hypotheses are discharged for actual slices."""
    def u8s(values):
        return "[" + ", ".join(f"{v}#u8" for v in values) + "]"

    lines = [HEADER, "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", ""]
    for name, src, lit, ops, cap, expected, tgt in cases(root):
        if expected != "ok":
            continue
        op_list = []
        for parts in ops:
            ctor = {"K": "Keep", "D": "Delete", "I": "Insert"}[parts[0]]
            op_list.append(".{} {}".format(ctor, " ".join(f"{p}#usize" for p in parts[1:])))
        final = tgt + [204] * (cap - len(tgt))
        lines += [
            f"namespace VerifiedDiff.PublicFixtures.{name}",
            f"def source : Slice U8 := Slice.from {u8s(src)} (by scalar_tac)",
            "def program : vdiff_contracts.patch.PatchProgram :=",
            f"  ⟨Slice.from [{', '.join(op_list)}] (by scalar_tac), Slice.from {u8s(lit)} (by scalar_tac)⟩",
            f"def out : Slice U8 := Slice.from (List.replicate {cap} 204#u8) (by scalar_tac)",
            "theorem success : apply.apply source program out",
            f"    ⦃ result buffer => absResult (fun n => n.val) result = .ok {len(tgt)} ∧",
            f"      buffer.val = {u8s(final)} ⦄ := by",
            f"  simpa [out] using apply_success source program out {u8s(tgt)}",
            "    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning"
            f"{', Spec.toEdit, absOp' if op_list else ''}])",
            "    (by simp [out])",
            f"end VerifiedDiff.PublicFixtures.{name}",
            ""]
    return "\n".join(lines)


NORMALIZE_HEADER = "-- Generated from conformance/normalize.tsv by tools/fixtures.py."
# The recorded target has 64-bit usize; Rust tests read MAX as usize::MAX.
USIZE_MAX = 2**64 - 1
KINDS = {"K": ("keep", "Keep"), "D": ("delete", "Delete"), "I": ("insert", "Insert")}


def normalize_cases(root: Path):
    for line in (root / "conformance/normalize.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, spans, expected, canonical = line.split()

        def parse(value):
            result = []
            for span in ([] if value == "-" else value.split(",")):
                kind, length = span.split(":")
                match = re.fullmatch(r"MAX(?:-(\d+))?|(\d+)", length)
                if kind not in KINDS or not match:
                    raise ValueError(f"malformed span {span!r} in {name}")
                if match.group(2) is None:
                    result.append((kind, USIZE_MAX - int(match.group(1) or 0), True))
                else:
                    result.append((kind, int(match.group(2)), False))
            return result

        yield name, parse(spans), expected, parse(canonical)


def render_normalize(root: Path) -> str:
    """Kernel-check each row against the bounded specification at the recorded
    width, and apply the public success theorem to concrete Rust-model slices
    for valid rows whose lengths are small literals."""
    def spec(spans):
        return "[" + ", ".join(f"⟨.{KINDS[k][0]}, {n}⟩" for k, n, _ in spans) + "]"

    lines = [NORMALIZE_HEADER, "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.NormalizeFixtures", ""]
    for name, spans, expected, canonical in normalize_cases(root):
        bounded = f"Spec.normalizeBounded {USIZE_MAX} {spec(spans)}"
        if expected == "ok":
            lines.append(f"theorem {name}_outcome : {bounded} = .ok {spec(canonical)} := by decide")
            lines.append(f"theorem {name}_canonical : Spec.normalize {spec(spans)} = some {spec(canonical)} := by decide")
        else:
            lines.append(f"theorem {name}_outcome : {bounded} = .error .{expected} := by decide")
        lines.append("")
    lines += ["end VerifiedDiff.NormalizeFixtures", ""]
    for name, spans, expected, canonical in normalize_cases(root):
        if expected != "ok" or any(big for _, _, big in spans):
            continue
        rust = ", ".join(f"⟨.{KINDS[k][1]}, {n}#usize⟩" for k, n, _ in spans)
        lines += [
            f"namespace VerifiedDiff.NormalizeFixtures.{name}",
            f"def spans : Slice vdiff_contracts.span.Span := Slice.from [{rust}] (by scalar_tac)",
            "theorem success : normalize.normalize spans",
            "    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧",
            f"      start.val + {len(canonical)} = spans.length ∧",
            f"      (buffer.val.drop start.val).map absSpan = {spec(canonical)} ∧",
            "      buffer.val.take start.val = spans.val.take start.val ⦄ :=",
            f"  normalize_success spans {spec(canonical)}",
            "    (by simp [spans, Spec.normalize" + (", absSpan, absKind, Spec.cons" if spans else "") + "])",
            ("    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs\n"
             f"        rcases hs with {' | '.join(['rfl'] * len(canonical))}\n        all_goals (simp; scalar_tac))"
             if canonical else "    (by simp)"),
            f"end VerifiedDiff.NormalizeFixtures.{name}",
            ""]
    return "\n".join(lines)


VDP1_HEADER = "-- Generated from conformance/vdp1.tsv by tools/fixtures.py."
SPEC_KINDS = {"K": "keep", "D": "delete", "I": "insert"}


def vdp1_cases(root: Path):
    for line in (root / "conformance/vdp1.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, limits, data, expected, spans, literals = line.split("\t")
        source, target, operations, payload = (int(x) for x in limits.split(","))
        span_list = [] if spans == "-" else [(s.split(":")[0], int(s.split(":")[1])) for s in spans.split(",")]
        if any(k not in SPEC_KINDS for k, _ in span_list):
            raise ValueError(f"malformed span in {name}")
        yield (name, (source, target, operations, payload), [] if data == "-" else list(bytes.fromhex(data)),
               expected, span_list, [] if literals == "-" else list(bytes.fromhex(literals)))


def render_vdp1(root: Path) -> str:
    """Kernel-check every row against the specification decoder."""
    lines = [VDP1_HEADER, "import VerifiedDiff.Spec.Vdp1", "",
             "namespace VerifiedDiff.Vdp1Fixtures", "open VerifiedDiff.Spec VerifiedDiff.Spec.Vdp1", "",
             "set_option maxRecDepth 100000", ""]
    for name, (s, t, o, p), data, expected, spans, literals in vdp1_cases(root):
        call = f"decode ⟨{s}, {t}, {o}, {p}⟩ {data}"
        if expected == "ok":
            spec = "[" + ", ".join(f"⟨.{SPEC_KINDS[k]}, {n}⟩" for k, n in spans) + "]"
            lines.append(f"theorem {name} : ({call}).map (fun d => (d.spans, d.literals)) =\n"
                         f"    .ok ({spec}, {literals}) := by decide")
        else:
            lines.append(f"theorem {name} : {call} = .error .{expected} := by decide")
        lines.append("")
    return "\n".join(lines) + "end VerifiedDiff.Vdp1Fixtures\n"


def render_vdp1_public(root: Path) -> str:
    """Apply `apply_patch_success` to concrete Rust-model values for the small
    valid rows, so its hypotheses are discharged for actual slices."""
    def u8s(values):
        return "[" + ", ".join(f"{v}#u8" for v in values) + "]"

    lines = [VDP1_HEADER, "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "", "set_option maxRecDepth 100000", ""]
    for name, (s, t, o, p), data, expected, spans, literals in vdp1_cases(root):
        source_length = int.from_bytes(bytes(data[16:24]), "little") if len(data) >= 24 else 0
        target_length = int.from_bytes(bytes(data[24:32]), "little") if len(data) >= 32 else 0
        if expected != "ok" or source_length > 64 or target_length > 64:
            continue
        digests = data[48:144]
        header = (f"⟨{source_length}, {target_length}, {len(spans)}, {len(data) - 144}, "
                  f"{digests[:32]}, {digests[32:64]}, {digests[64:96]}⟩")
        spec = "[" + ", ".join(f"⟨.{SPEC_KINDS[k]}, {n}⟩" for k, n in spans) + "]"
        lines += [
            f"namespace VerifiedDiff.Vdp1PublicFixtures.{name}",
            f"def source : Slice U8 := Slice.from (List.replicate {source_length} 65#u8) (by scalar_tac)",
            f"def patch : Slice U8 := Slice.from {u8s(data)} (by scalar_tac)",
            f"def out : Slice U8 := Slice.from (List.replicate {target_length} 204#u8) (by scalar_tac)",
            f"def limits : vdiff_contracts.vdp1.Limits := ⟨{s}#usize, {t}#usize, {o}#usize, {p}#usize⟩",
            f"def doc : Spec.Vdp1.Document := ⟨{header}, {spec}, {literals}⟩",
            "theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by",
            "  decide",
            "theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,",
            "    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧",
            "    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧",
            "    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=",
            "  apply_patch_success source patch out limits doc",
            "  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1",
            "  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2",
            "  (by decide) (by decide)",
            f"end VerifiedDiff.Vdp1PublicFixtures.{name}",
            ""]
    return "\n".join(lines)


DIFF_HEADER = "-- Generated from conformance/diff.tsv by tools/fixtures.py."


def diff_cases(root: Path):
    for line in (root / "conformance/diff.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, source, target, spans = line.split("\t")
        span_list = [] if spans == "-" else [(s.split(":")[0], int(s.split(":")[1])) for s in spans.split(",")]
        if any(k not in SPEC_KINDS for k, _ in span_list):
            raise ValueError(f"malformed span in {name}")
        yield (name, [] if source == "-" else list(bytes.fromhex(source)),
               [] if target == "-" else list(bytes.fromhex(target)), span_list)


def spec_spans(spans) -> str:
    return "[" + ", ".join(f"⟨.{SPEC_KINDS[k]}, {n}⟩" for k, n in spans) + "]"


def render_diff(root: Path) -> str:
    """Kernel-check the `dp-delete-first-v1` golden script of every row."""
    lines = [DIFF_HEADER, "import VerifiedDiff.Spec.Diff", "",
             "namespace VerifiedDiff.DiffFixtures", "open VerifiedDiff.Spec", ""]
    for name, source, target, spans in diff_cases(root):
        lines.append(f"theorem {name} : diff ({source} : List Nat) {target} = {spec_spans(spans)} := by decide")
        lines.append("")
    return "\n".join(lines) + "end VerifiedDiff.DiffFixtures\n"


def render_diff_public(root: Path) -> str:
    """Apply `diff_success` to concrete Rust-model slices with an exact-size
    table and output, so its hypotheses are discharged for actual values."""
    def u8s(values):
        return "[" + ", ".join(f"{v}#u8" for v in values) + "]"

    lines = [DIFF_HEADER, "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", ""]
    for name, source, target, spans in diff_cases(root):
        spec = spec_spans(spans)
        lines += [
            f"namespace VerifiedDiff.DiffPublicFixtures.{name}",
            f"def source : Slice U8 := Slice.from {u8s(source)} (by scalar_tac)",
            f"def target : Slice U8 := Slice.from {u8s(target)} (by scalar_tac)",
            f"def table : Slice Usize := Slice.from (List.replicate {(len(source) + 1) * (len(target) + 1)} 0#usize)"
            " (by scalar_tac)",
            f"def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate {len(spans)} ⟨.Keep, 0#usize⟩)"
            " (by scalar_tac)",
            f"theorem script : Spec.diff source.val target.val = {spec} := by decide",
            "theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧",
            f"    (out'.val.take k.val).map absSpan = {spec} ∧",
            "    out'.val.drop k.val = out.val.drop k.val ⦄ := by",
            "  rw [← script]",
            "  exact diff_success source target table out (by decide) (by rw [script]; decide)",
            f"end VerifiedDiff.DiffPublicFixtures.{name}",
            ""]
    return "\n".join(lines)


def plan_cases(root: Path):
    for line in (root / "conformance/plan.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, source, target, spans, expected, literals, payload = line.split("\t")
        span_list = [] if spans == "-" else [(s.split(":")[0], int(s.split(":")[1])) for s in spans.split(",")]
        if any(k not in SPEC_KINDS or n < 0 for k, n in span_list):
            raise ValueError(f"malformed span in {name}")

        def data(value):
            return [] if value == "-" else list(bytes.fromhex(value))

        yield name, data(source), data(target), span_list, expected, data(literals), data(payload)


def render_plan(root: Path) -> str:
    """Specification-level M1d lowering fixtures; Rust byte emission remains pending.
    Successful rows pin literal selection and exact payload bytes independently
    of the encoder. The toy digest makes finalization observable, not secure."""
    lines = ["-- Generated from conformance/plan.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Proofs.Plan", "", "namespace VerifiedDiff.PlanFixtures",
             "open VerifiedDiff.Spec", "", "set_option maxRecDepth 100000", "",
             "def toyDigest (bytes : List Nat) : List Nat := List.replicate 32 (bytes.length % 256)", ""]
    for name, source, target, spans, expected, literals, payload in plan_cases(root):
        sp = spec_spans(spans)
        call = f"Plan.check ({source} : List Nat) {target} {sp}"
        result = ".ok ()" if expected == "ok" else f".error .{expected}"
        lines.append(f"theorem {name}_outcome : {call} = {result} := by decide")
        if expected == "ok":
            doc = f"Plan.lower toyDigest {source} {target} {sp}"
            lines += [
                f"theorem {name}_valid : Plan.Valid ({source} : List Nat) {target} {sp} :=",
                f"  (Plan.check_ok_iff _ _ _).mp {name}_outcome",
                f"theorem {name}_literals : Plan.literals ({target} : List Nat) {sp} = {literals} := by decide",
                f"theorem {name}_payload : Vdp1.payload (Plan.literals {target} {sp}) {sp} = {payload} := by decide",
                f"theorem {name}_reconstructs : meaning {source} (edits ({doc}).literals ({doc}).spans) = some {target} :=",
                f"  Plan.lower_meaning toyDigest {name}_valid",
                f"theorem {name}_header : ({doc}).header =",
                f"    ⟨{len(source)}, {len(target)}, {len(spans)}, {len(payload)},",
                f"      List.replicate 32 {len(source)}, List.replicate 32 {len(target)},",
                f"      List.replicate 32 {len(payload)}⟩ := by decide",
                f"theorem {name}_roundtrip : Vdp1.strictDecode toyDigest",
                f"    ⟨{len(source)}, {len(target)}, {len(spans)}, {len(payload)}⟩ ({doc}).encode = .ok ({doc}) := by decide",
            ]
        lines.append("")
    lines += ["-- This accepted plan costs two, although keeping the byte costs zero.",
              "theorem acceptance_is_not_optimality :",
              "    cost (planEdits [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]) = 2 ∧",
              "    meaning [97] [.keep 1] = some [97] ∧",
              "    cost ([.keep 1] : List (Edit Nat)) = 0 := by decide", "",
              "end VerifiedDiff.PlanFixtures", ""]
    return "\n".join(lines)


def render_plan_public(root: Path) -> str:
    """Instantiate Rust refinement on every shared plan, including errors and
    exact binding of successful handles. No native evaluation is trusted."""
    def u8s(values):
        return "[" + ", ".join(f"{v}#u8" for v in values) + "]"

    lines = ["-- Generated from conformance/plan.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", ""]
    for name, source, target, spans, expected, _, _ in plan_cases(root):
        # Aeneas leaves usize width abstract. The 64-bit MAX hostile case is
        # checked by the Nat specification and native target; instantiate the
        # generic Rust theorem here only with width-independent literals.
        if any(n > 2**32 - 1 for _, n in spans):
            continue
        rust_spans = ", ".join(f"⟨.{KINDS[k][1]}, {n}#usize⟩" for k, n in spans)
        lines += [f"namespace VerifiedDiff.PlanPublicFixtures.{name}",
                  f"def source : Slice U8 := Slice.from {u8s(source)} (by scalar_tac)",
                  f"def target : Slice U8 := Slice.from {u8s(target)} (by scalar_tac)",
                  f"def spans : Slice vdiff_contracts.span.Span := Slice.from [{rust_spans}] (by scalar_tac)"]
        if expected == "ok":
            lines += ["theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>",
                      "    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=",
                      "  validate_plan_success source target spans .DpDeleteFirstV1",
                      "    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))"]
        else:
            lines += ["theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>",
                      f"    absPlanResult id r = .error .{expected} ⦄ := by",
                      "  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)",
                      "  intro r h",
                      f"  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .{expected} := by decide",
                      "  simpa only [hc, Except.map] using h"]
        lines += [f"end VerifiedDiff.PlanPublicFixtures.{name}", ""]
    return "\n".join(lines)


def encoding_cases(root: Path):
    plans = {row[0]: row for row in plan_cases(root)}
    for line in (root / "conformance/encoding.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, plan, src, tgt, ops, pay, cap, expected, payload, total = line.split("\t")
        if plans[plan][4] != "ok":
            raise ValueError(f"encoding fixture {name} references an invalid plan")
        yield name, plans[plan], tuple(map(int, (src, tgt, ops, pay))), int(cap), expected, int(payload), int(total)


def render_encoding(root: Path) -> str:
    lines = ["-- Generated from conformance/encoding.tsv and plan.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "import VerifiedDiff.PlanPublicFixtures", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "", "set_option maxRecDepth 4096", ""]
    for name, plan_row, limits, capacity, expected, payload, total in encoding_cases(root):
        plan_name, source, target, spans, _, _, wire = plan_row
        lim = "⟨" + ", ".join(map(str, limits)) + "⟩"
        rust_lim = "⟨" + ", ".join(f"{n}#usize" for n in limits) + "⟩"
        final = (f"List.replicate 144 0 ++ {wire} ++ List.replicate {capacity-total} 165"
                 if expected == "ok" else f"List.replicate {capacity} 165")
        result = f".ok ⟨{payload}, {total}⟩" if expected == "ok" else f".error .{expected}"
        outcome_proof = (["  decide"] if expected in ("sourceLimit", "targetLimit", "operationLimit") else [
            f"  have hm : ¬ Usize.max < {total} := by scalar_tac",
            "  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]"])
        lines += [f"namespace VerifiedDiff.EncodingFixtures.{name}",
                  f"open VerifiedDiff.PlanPublicFixtures.{plan_name}",
                  "def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩",
                  "theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1",
                  f"    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.{plan_name}.success",
                  f"theorem outcome : Spec.Encoding.preflight Usize.max {lim}",
                  f"    {len(source)} {len(target)} {spec_spans(spans)} {capacity} = {result} := by",
                  *outcome_proof,
                  "theorem rust_outcome : encoding.preflight validated",
                  f"    {rust_lim} {capacity}#usize ⦃ r => absEncodeResult absStorage r = {result} ⦄ := by",
                  f"  apply spec_mono (preflight_refines validated {rust_lim} {capacity}#usize)",
                  "  intro r hr",
                  "  exact hr.trans outcome",
                  f"def out : Slice U8 := Slice.from (List.replicate {capacity} 165#u8) (by scalar_tac)",
                  "theorem valid : PlanWf validated :=",
                  "  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)",
                  "theorem rust_staging : encoding.spool validated",
                  f"    {rust_lim} out ⦃ r buffer => absEncodeResult absStorage r = {result} ∧",
                  f"      buffer.val.map (·.val) = {final} ⦄ := by",
                  f"  apply spec_mono (spool_refines validated {rust_lim} out valid)",
                  "  rintro ⟨r, buffer⟩ ⟨hr, _⟩",
                  f"  have hs : Spec.Encoding.spool Usize.max {lim} {len(source)} {target}",
                  f"      {spec_spans(spans)} (List.replicate {capacity} 165) = ({result}, {final}) := by",
                  "    unfold Spec.Encoding.spool",
                  "    simp only [List.length_cons, List.length_nil, List.length_replicate]",
                  "    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]",
                  "    try rfl",
                  "  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr",
                  "  exact Prod.mk.inj (hr.trans hs)",
                  f"end VerifiedDiff.EncodingFixtures.{name}", ""]
    return "\n".join(lines)


def finalized_cases(root: Path):
    cases = {row[0]: row for row in encoding_cases(root)}
    seen = set()
    for line in (root / "conformance/finalized.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, encoded = line.split("\t")
        if name in seen or name not in cases:
            raise ValueError(f"duplicate or unknown finalized fixture {name}")
        seen.add(name)
        row = cases[name]
        wire = [] if encoded == "-" else list(bytes.fromhex(encoded))
        if (row[4] == "ok" and len(wire) != row[6]) or (row[4] != "ok" and wire):
            raise ValueError(f"invalid finalized byte length {name}")
        yield row, wire
    if seen != cases.keys():
        raise ValueError("finalized fixtures must cover every encoding fixture")


def render_finalized(root: Path) -> str:
    lines = ["-- Generated from conformance/finalized.tsv, encoding.tsv and plan.tsv.",
             "import VerifiedDiff.EncodingFixtures", "import VerifiedDiff.PlanFixtures", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "", "set_option maxRecDepth 4096", "",
             "namespace VerifiedDiff.FinalizedFixtures", "",
             "-- A total, explicitly noncryptographic test provider.",
             "def toyProvider : vdiff_contracts.encoding.DigestProvider Unit :=",
             "  ⟨fun _ bytes => ok (Array.repeat 32#usize ⟨BitVec.ofNat 8 bytes.length⟩)⟩", "",
             "theorem toyProvider_spec : DigestProviderSpec toyProvider () PlanFixtures.toyDigest := by",
             "  intro bytes",
             "  simp only [toyProvider, PlanFixtures.toyDigest, WP.spec_ok, Array.repeat_val, List.map_replicate, List.length_map]", "  rfl", ""]
    for row, wire in finalized_cases(root):
        name, plan_row, limits, capacity, expected, payload, total = row
        plan_name, source, target, spans, _, _, _ = plan_row
        lim = "⟨" + ", ".join(map(str, limits)) + "⟩"
        rust_lim = "⟨" + ", ".join(f"{n}#usize" for n in limits) + "⟩"
        final = (f"{wire} ++ List.replicate {capacity-total} 165"
                 if expected == "ok" else f"List.replicate {capacity} 165")
        result = f".ok ⟨{payload}, {total}⟩" if expected == "ok" else f".error .{expected}"
        lines += [f"namespace {name}",
                  f"open VerifiedDiff.EncodingFixtures.{name}",
                  f"open VerifiedDiff.PlanPublicFixtures.{plan_name}",
                  "theorem finalized : encoding.encode toyProvider validated",
                  f"    {rust_lim} out () ⦃ r buffer => absEncodeResult absEncoded r = {result} ∧",
                  f"      buffer.val.map (·.val) = {final} ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by",
                  f"  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated {rust_lim} out valid)",
                  "  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩",
                  f"  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max {lim} {source} {target}",
                  f"      {spec_spans(spans)} (List.replicate {capacity} 165) = ({result}, {final}) := by",
                  "    unfold Spec.Encoding.encode",
                  "    simp only [List.length_cons, List.length_nil, List.length_replicate]",
                  "    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]",
                  "    try rfl",
                  "  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr",
                  "  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩",
                  f"end {name}", ""]
    lines += ["end VerifiedDiff.FinalizedFixtures", ""]
    return "\n".join(lines)


def admission_cases(root: Path):
    for line in (root / "conformance/admission.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, n, m, limit, expected, count = line.split()
            yield name, n, m, limit, expected, count


def render_admission(root: Path) -> str:
    lines = ["-- Generated from conformance/admission.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.AdmissionFixtures", ""]
    for name, n, m, limit, expected, count in admission_cases(root):
        def number(s):
            if s == "MAX":
                return USIZE_MAX
            if s.startswith("MAX-"):
                return USIZE_MAX - int(s[4:])
            return int(s)
        result = f".ok {number(count)}" if expected == "ok" else f".error .{expected}"
        lines += [f"theorem {name}_spec : Spec.Admission.referenceCells {USIZE_MAX} {number(limit)}",
                  f"    {number(n)} {number(m)} = {result} := by decide", ""]
        # MAX cases use the recorded 64-bit target in Nat and native tests;
        # Aeneas keeps usize width abstract. The general refinement covers both.
        if any("MAX" in s for s in (n, m, limit)):
            continue
        lines += [f"theorem {name}_rust : vdiff_kernel.admission.reference_cells {n}#usize {m}#usize {limit}#usize",
                  f"    ⦃ r => absWorkspaceResult (·.val) r = {result} ⦄ := by",
                  f"  apply spec_mono (reference_cells_refines {n}#usize {m}#usize {limit}#usize)",
                  "  intro r h",
                  f"  have hs : Spec.Admission.referenceCells Usize.max {limit} {n} {m} = {result} := by",
                  "    have hm : 65535 ≤ Usize.max := by scalar_tac",
                  "    unfold Spec.Admission.referenceCells Spec.cells",
                  "    norm_num", "    omega",
                  "  exact h.trans hs", ""]
    lines += ["end VerifiedDiff.AdmissionFixtures", ""]
    return "\n".join(lines)


def workspace_cases(root: Path):
    for line in (root / "conformance/workspace.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            fields = line.split()
            if len(fields) != 13:
                raise ValueError("workspace fixture must have 13 fields")
            yield fields


def render_workspace(root: Path) -> str:
    lines = ["-- Generated from conformance/workspace.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.WorkspaceFixtures", ""]
    def number(s):
        if s == "MAX": return USIZE_MAX
        if s == "HALF": return USIZE_MAX // 2
        if s.startswith("MAX-"): return USIZE_MAX - int(s[4:])
        return int(s)
    for fields in workspace_cases(root):
        name, ns, ms, cb, sb, am, lc, ls, lb, expected, rc, rs, rb = fields
        n, m, c, b, a, x, y, z = map(number, fields[1:9])
        result = (f".ok ⟨{number(rc)}, {number(rs)}, {number(rb)}⟩" if expected == "ok"
                  else f".error .{expected}")
        layout = f"⟨{c}, {b}, {a}⟩"
        limits = f"⟨{x}, {y}, {z}⟩"
        lines += [f"theorem {name}_spec : Spec.Workspace.referenceStorage {USIZE_MAX}",
                  f"    {layout} {limits} {n} {m} = {result} := by decide", ""]
        if any("MAX" in s or s == "HALF" for s in fields[1:9]):
            continue
        rust_layout = f"⟨{c}#usize, {b}#usize, {a}#usize⟩"
        rust_limits = f"⟨{x}#usize, {y}#usize, {z}#usize⟩"
        cells, spans = (n + 1) * (m + 1), n + m
        bounds = sorted(set([cells, spans, cells * c, spans * b, cells * c + spans * b]))
        if max(bounds) > 65535:
            raise ValueError("portable workspace fixture exceeds its proved small bound")
        facts = ", ".join(f"show ¬Usize.max < {v} by omega" for v in bounds)
        lines += [f"theorem {name}_rust : vdiff_kernel.workspace.reference_storage {n}#usize {m}#usize",
                  f"    {rust_layout} {rust_limits} ⦃ r => absStorageResult absReferenceStorage r = {result} ⦄ := by",
                  f"  apply spec_mono (reference_storage_refines {n}#usize {m}#usize {rust_layout} {rust_limits})",
                  "  intro r h",
                  f"  have hs : Spec.Workspace.referenceStorage Usize.max {layout} {limits} {n} {m} = {result} := by",
                  "    have hm : 65535 ≤ Usize.max := by scalar_tac",
                  "    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,",
                  f"      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, {facts}]",
                  "  exact h.trans hs", ""]
    lines += ["end VerifiedDiff.WorkspaceFixtures", ""]
    return "\n".join(lines)


def fuel_cases(root: Path):
    for line in (root / "conformance/fuel.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            fields = line.split()
            if len(fields) != 10:
                raise ValueError("fuel fixture must have 10 fields")
            yield fields


def render_fuel(root: Path) -> str:
    lines = ["-- Generated from conformance/fuel.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Refinement.Fuel", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.FuelFixtures", "",
             "private theorem small_valid (s : vdiff_kernel.fuel.Ledger)",
             "    (h : Spec.Fuel.Valid 65535 (absLedger s)) : Spec.Fuel.Valid Usize.max (absLedger s) :=",
             "  ⟨h.1.trans (by scalar_tac), h.2⟩", ""]
    def number(s):
        if s == "MAX": return USIZE_MAX
        if s.startswith("MAX-"): return USIZE_MAX - int(s[4:])
        return int(s)
    for f in fuel_cases(root):
        name, total, cleanup, actions, outcomes, comp, clean, grant, active, cleaning = f
        total, cleanup = number(total), number(cleanup)
        if outcomes == "cleanupLimit":
            lines += [f"theorem {name}_spec : Spec.Fuel.create {total} {cleanup} = .error .cleanupLimit := by decide", ""]
            continue
        initial = f"⟨{total - cleanup}, {cleanup}, 0, false, false⟩"
        lines += [f"def {name}_s0 : Spec.Fuel.Ledger := {initial}",
                  f"theorem {name}_create : Spec.Fuel.create {total} {cleanup} = .ok {name}_s0 := by decide"]
        steps = [] if actions == "-" else actions.split(",")
        expected = [] if outcomes == "-" else outcomes.split(",")
        if len(steps) != len(expected):
            raise ValueError("fuel action/outcome lengths differ")
        portable = "MAX" not in " ".join(f)
        for i, (action, outcome) in enumerate(zip(steps, expected)):
            parts = action.split(":")
            args = list(map(number, parts[1:]))
            operation = {"R": "reserve", "S": "settle", "C": "startCleanup"}[parts[0]]
            rust_operation = {"R": "reserve", "S": "settle", "C": "start_cleanup"}[parts[0]]
            result = (f".ok {number(outcome[3:])}" if parts[0] == "R" else ".ok ()") if outcome.startswith("ok:") else f".error .{outcome}"
            call = f"Spec.Fuel.{operation} {name}_s{i}" + "".join(f" {x}" for x in args)
            lines += [f"def {name}_s{i+1} : Spec.Fuel.Ledger := ({call}).2",
                      f"theorem {name}_step{i} : ({call}).1 = {result} := by decide"]
            if portable:
                # Construct the Rust model state from the independent Nat state.
                lines += [f"def {name}_r{i} : vdiff_kernel.fuel.Ledger :=",
                          f"  ⟨Usize.ofNat {name}_s{i}.computation (by decide),",
                          f"    Usize.ofNat {name}_s{i}.cleanup (by decide),",
                          f"    Usize.ofNat {name}_s{i}.grant (by decide),",
                          f"    {name}_s{i}.active, {name}_s{i}.cleaning⟩"]
                refine = {"R": "fuel_reserve_refines", "S": "fuel_settle_refines", "C": "fuel_cleanup_refines"}[parts[0]]
                abstract = "(·.val)" if parts[0] == "R" else "id"
                rust_args = "".join(f" {x}#usize" for x in args)
                wf = f" (small_valid {name}_r{i} (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide))" if parts[0] == "S" else ""
                nat_args = "".join(f" {x}" for x in args)
                lines += [f"theorem {name}_rust{i} : vdiff_kernel.fuel.{rust_operation} {name}_r{i}{rust_args}",
                          f"    ⦃ r t => (absFuelResult {abstract} r, absLedger t) = ({result}, {name}_s{i+1}) ⦄ := by",
                          f"  apply spec_mono ({refine} {name}_r{i}{rust_args}{wf})",
                          "  rintro ⟨r, t⟩ h",
                          f"  have hs : Spec.Fuel.{operation} (absLedger {name}_r{i}){nat_args} = ({result}, {name}_s{i+1}) := by decide",
                          "  exact h.trans hs"]
        final = f"⟨{number(comp)}, {number(clean)}, {number(grant)}, {active}, {cleaning}⟩"
        lines += [f"theorem {name}_final : {name}_s{len(steps)} = {final} := by decide", ""]
    lines += ["end VerifiedDiff.FuelFixtures", ""]
    return "\n".join(lines)


def coordinator_cases(root: Path):
    for line in (root / "conformance/coordinator.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            fields = line.split()
            if len(fields) != 11:
                raise ValueError("coordinator fixture must have eleven fields")
            yield fields


# Per action letter: Spec function, Rust function, refinement lemma, abstraction of the result.
COORDINATOR_OPS = {
    "R": ("reserve", "reserve", "coordinator_reserve_refines", "(·.val)"),
    "S": ("settle", "settle", "coordinator_settle_refines", "id"),
    "D": ("enterDiffing", "enter_diffing", "coordinator_enter_diffing_refines", "id"),
    "K": ("enterChecking", "enter_checking", "coordinator_enter_checking_refines", "id"),
    "E": ("enterEncoding", "enter_encoding", "coordinator_enter_encoding_refines", "id"),
    "C": ("startCleanup", "start_cleanup", "coordinator_start_cleanup_refines", "id"),
    "F": ("fail", "fail", "coordinator_fail_refines", "id"),
    "X": ("finish", "finish", "coordinator_finish_refines", "id"),
}
COORDINATOR_PHASES = {"preparing": "Preparing", "diffing": "Diffing", "checking": "Checking",
                      "encoding": "Encoding", "cleaning": "Cleaning", "done": "Done", "failed": "Failed"}


def coordinator_result(outcome: str, letter: str) -> str:
    if outcome.startswith("ok"):
        if letter == "R":
            return f".ok {outcome.split(':')[1] if ':' in outcome else 0}"
        return ".ok ()"
    if outcome.startswith("fuel."):
        return f".error (.fuel .{outcome[len('fuel.'):]})"
    return f".error .{outcome}"


def render_coordinator(root: Path) -> str:
    lines = ["-- Generated from conformance/coordinator.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Refinement.Coordinator", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.CoordinatorFixtures", "",
             "def jobRef : Spec.Coordinator.JobRef := ⟨7, 3, 1⟩",
             "def stranger : Spec.Coordinator.JobRef := ⟨7, 3, 2⟩",
             "def rustJob : vdiff_contracts.coordinator.JobRef :=",
             "  { job := Usize.ofNat 7 (by decide), request := Usize.ofNat 3 (by decide),",
             "    generation := Usize.ofNat 1 (by decide) }",
             "def rustStranger : vdiff_contracts.coordinator.JobRef :=",
             "  { job := Usize.ofNat 7 (by decide), request := Usize.ofNat 3 (by decide),",
             "    generation := Usize.ofNat 2 (by decide) }", "",
             "def rustPhase : Spec.Coordinator.Phase → vdiff_contracts.coordinator.Phase",
             "  | .preparing => .Preparing",
             "  | .diffing => .Diffing",
             "  | .checking => .Checking",
             "  | .encoding => .Encoding",
             "  | .cleaning => .Cleaning",
             "  | .done => .Done",
             "  | .failed => .Failed", "",
             "private theorem valid_small (c : vdiff_kernel.coordinator.Coordinator)",
             "    (h : Spec.Coordinator.Valid 65535 (absCoordinator c)) :",
             "    Spec.Coordinator.Valid Usize.max (absCoordinator c) :=",
             "  ⟨h.1.trans (by scalar_tac), h.2⟩", ""]
    for f in coordinator_cases(root):
        name, total, cleanup, actions, outcomes, phase, comp, clean, grant, active, cleaning = f
        total_n, cleanup_n = int(total), int(cleanup)
        if outcomes == "cleanupLimit":
            lines += [f"theorem {name}_spec_admit : Spec.Coordinator.admit jobRef {total} {cleanup} = .error .cleanupLimit := by decide",
                      f"theorem {name}_rust_admit : vdiff_kernel.coordinator.admit rustJob {total}#usize {cleanup}#usize",
                      "    ⦃ r => absCoordinatorResult absCoordinator r = .error .cleanupLimit ⦄ := by",
                      f"  apply spec_mono (coordinator_admit_refines rustJob {total}#usize {cleanup}#usize)",
                      "  intro r h",
                      "  exact h.trans (by decide)", ""]
            continue
        lines += [f"def {name}_c0 : Spec.Coordinator.Coordinator :=",
                  f"  ⟨jobRef, ⟨{total_n - cleanup_n}, {cleanup_n}, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩",
                  f"theorem {name}_spec_admit : Spec.Coordinator.admit jobRef {total} {cleanup} = .ok {name}_c0 := by decide",
                  f"theorem {name}_rust_admit : vdiff_kernel.coordinator.admit rustJob {total}#usize {cleanup}#usize",
                  f"    ⦃ r => absCoordinatorResult absCoordinator r = .ok {name}_c0 ⦄ := by",
                  f"  apply spec_mono (coordinator_admit_refines rustJob {total}#usize {cleanup}#usize)",
                  "  intro r h",
                  "  exact h.trans (by decide)", ""]
        steps = [] if actions == "-" else actions.split(",")
        expected = [] if outcomes == "-" else outcomes.split(",")
        if len(steps) != len(expected):
            raise ValueError(f"{name}: coordinator action/outcome lengths differ")
        for i, (step, outcome) in enumerate(zip(steps, expected)):
            stranger_step = step.startswith("w")
            body = step[1:] if stranger_step else step
            parts = body.split(":")
            letter = parts[0]
            spec_fn, rust_fn, refine, abstract = COORDINATOR_OPS[letter]
            args = parts[1:]
            who_spec = "stranger" if stranger_step else "jobRef"
            who_rust = "rustStranger" if stranger_step else "rustJob"
            result = coordinator_result(outcome, letter)
            nat_args = "".join(f" {x}" for x in args)
            rust_args = "".join(f" {x}#usize" for x in args)
            hv = (f" (valid_small {name}_r{i} (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid "
                  "Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide))") if letter == "S" else ""
            lines += [
                f"def {name}_r{i} : vdiff_kernel.coordinator.Coordinator :=",
                f"  ⟨rustJob, ⟨Usize.ofNat {name}_c{i}.ledger.computation (by decide),",
                f"    Usize.ofNat {name}_c{i}.ledger.cleanup (by decide),",
                f"    Usize.ofNat {name}_c{i}.ledger.grant (by decide),",
                f"    {name}_c{i}.ledger.active, {name}_c{i}.ledger.cleaning⟩, rustPhase {name}_c{i}.phase⟩",
                f"def {name}_c{i+1} : Spec.Coordinator.Coordinator :=",
                f"  (Spec.Coordinator.{spec_fn} {name}_c{i} {who_spec}{nat_args}).2",
                f"theorem {name}_step{i} : (Spec.Coordinator.{spec_fn} {name}_c{i} {who_spec}{nat_args}).1 = {result} := by decide",
                f"theorem {name}_rust{i} : vdiff_kernel.coordinator.{rust_fn} {name}_r{i} {who_rust}{rust_args}",
                f"    ⦃ r t => (absCoordinatorResult {abstract} r, absCoordinator t) = ({result}, {name}_c{i+1}) ⦄ := by",
                f"  apply spec_mono ({refine} {name}_r{i} {who_rust}{rust_args}{hv})",
                "  rintro ⟨r, t⟩ h",
                f"  have hs : Spec.Coordinator.{spec_fn} (absCoordinator {name}_r{i}) (absJobRef {who_rust}){nat_args}",
                f"      = ({result}, {name}_c{i+1}) := by decide",
                "  exact h.trans hs", ""]
        lines += [f"theorem {name}_final : {name}_c{len(steps)} =",
                  f"  ⟨jobRef, ⟨{comp}, {clean}, {grant}, {active}, {cleaning}⟩, Spec.Coordinator.Phase.{phase}⟩ := by decide", ""]
    lines += ["end VerifiedDiff.CoordinatorFixtures", ""]
    return "\n".join(lines)


def sliced_cases(root: Path):
    for line in (root / "conformance/sliced.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            fields = line.split()
            if len(fields) != 8:
                raise ValueError("sliced fixture must have eight fields")
            yield fields


def render_sliced(root: Path) -> str:
    lines = ["-- Generated from conformance/sliced.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_engine VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", ""]
    for name, src, dst, table, capacity, grants, reports, script in sliced_cases(root):
        source = [] if src == "-" else list(bytes.fromhex(src))
        target = [] if dst == "-" else list(bytes.fromhex(dst))
        u8s = lambda data: "[" + ", ".join(f"{b}#u8" for b in data) + "]"
        lines += [f"namespace VerifiedDiff.SlicedFixtures.{name}",
                  f"def source : Slice U8 := Slice.from {u8s(source)} (by scalar_tac)",
                  f"def target : Slice U8 := Slice.from {u8s(target)} (by scalar_tac)",
                  f"def table : Slice Usize := Slice.from (List.replicate {table} 999#usize) (by scalar_tac)",
                  f"def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate {capacity} ⟨.Insert, 777#usize⟩) (by scalar_tac)"]
        if reports == "workspace":
            lines += ["theorem rust_rejects : sliced.start source target table out ⦃ r back =>",
                      "    r = .Err .Workspace ∧ ∀ t, back t = (table, out) ⦄ :=",
                      "  sliced_start_rejects source target table out (by decide)"]
        else:
            gs = [int(g) for g in grants.split(",")]
            rs = reports.split(",")
            if len(gs) != len(rs):
                raise ValueError("sliced grants/reports lengths differ")
            lines += ["def s0 := Spec.SlicedDiff.initial source.val target.val"]
            total = 0
            for i, (g, r) in enumerate(zip(gs, rs)):
                fields = r.split(":")
                used = int(fields[0]); total += used
                status = {"Y": ".yielded", "E": ".failed .outputCapacity", "C": ".complete " + fields[-1]}[fields[1]]
                lines += [f"def s{i+1} := (Spec.SlicedDiff.advance {capacity} {g} s{i}).2",
                          f"theorem report{i} : (Spec.SlicedDiff.advance {capacity} {g} s{i}).1 = {used} ∧",
                          f"    Spec.SlicedDiff.outcome s{i+1} = {status} := by decide"]
            ss = [] if script == "-" else [(v.split(":")[0], int(v.split(":")[1])) for v in script.split(",")]
            output = f"some ({spec_spans(ss)})" if rs[-1].split(":")[1] == "C" else "none"
            expected = f"({total}, {status}, {output})"
            rust_grants = "[" + ", ".join(f"{g}#usize" for g in gs) + "]"
            lines += [f"def grants : List Usize := {rust_grants}",
                      "theorem rust_observes : sliced.start source target table out ⦃ r _ =>",
                      f"    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = {expected} ⦄ ⦄ := by",
                      "  apply spec_mono (sliced_start_observe source target table out grants (by decide))",
                      "  rintro ⟨r, back⟩ ⟨s, hr, hs⟩",
                      "  refine ⟨s, hr, ?_⟩",
                      "  apply spec_mono hs",
                      "  intro o ho",
                      "  rw [ho]",
                      "  decide"]
        lines += [f"end VerifiedDiff.SlicedFixtures.{name}", ""]
    return "\n".join(lines)


def initialization_cases(root: Path):
    for line in (root / "conformance/initialization.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            fields = line.split()
            if len(fields) != 8:
                raise ValueError("initialization fixture must have eight fields")
            yield fields


def render_initialization(root: Path) -> str:
    lines = ["-- Generated from conformance/initialization.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Public", "",
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
             "open VerifiedDiff VerifiedDiff.Refinement", "",
             "namespace VerifiedDiff.InitializationFixtures", "",
             "abbrev History := List (Spec.Initialization.Action × Bool)", "",
             "def perform (failAfter : Option Nat) (action : Spec.Initialization.Action)",
             "    (history : History) : Bool × History :=",
             "  let accepted := failAfter != some history.length",
             "  (accepted, history ++ [(action, accepted)])", "",
             "def provider (failAfter : Option Nat) : vdiff_contracts.initialization.InitializationSink History :=",
             "  ⟨fun h => ok (perform failAfter .cell h), fun h => ok (perform failAfter .span h)⟩", "",
             "theorem provider_spec (failAfter : Option Nat) :",
             "    InitializationSinkSpec (provider failAfter) id (perform failAfter) := by",
             "  constructor <;> intro h <;> simp [InitializationSinkSpec, provider, perform, WP.spec_ok]", "",
             "def count (action : Spec.Initialization.Action) (history : History) : Nat :=",
             "  (history.filter (fun entry => entry.1 == action && entry.2)).length", ""]
    for name, cells, spans, fail_after, grants, reports, made_cells, made_spans in initialization_cases(root):
        fail = "none" if fail_after == "-" else "some " + fail_after
        gs = list(map(int, grants.split(",")))
        rs = reports.split(",")
        if len(gs) != len(rs):
            raise ValueError("initialization grants/reports lengths differ")
        lines += [f"namespace {name}", f"def failAfter : Option Nat := {fail}",
                  f"def s0 : Spec.Initialization.State History := Spec.Initialization.initial {cells} {spans} []"]
        total = 0
        for i, (grant, report) in enumerate(zip(gs, rs)):
            used, status = report.split(":")
            total += int(used)
            outcome = {"Y": ".yielded", "C": ".complete", "F": ".failed"}[status]
            lines += [f"def s{i+1} := (Spec.Initialization.advance (perform failAfter) {grant} s{i}).2",
                      f"theorem report{i} : (Spec.Initialization.advance (perform failAfter) {grant} s{i}).1 = {used} ∧",
                      f"    Spec.Initialization.outcome s{i+1} = {outcome} := by decide"]
        final = f"s{len(gs)}"
        lines += [f"theorem final_effects : count .cell {final}.storage = {made_cells} ∧",
                  f"    count .span {final}.storage = {made_spans} ∧ {final}.storage.length = {total} := by decide",
                  "def grants : List Usize := [" + ", ".join(f"{g}#usize" for g in gs) + "]",
                  f"theorem rust_observes : vdiff_kernel.initialization.start {cells}#usize {spans}#usize ⦃ s =>",
                  f"    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = ({total}, {outcome}, {final}) ⦄ ⦄ := by",
                  f"  let* ⟨s, hs⟩ ← initialization_start_refines {cells}#usize {spans}#usize ([] : History)",
                  "  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)",
                  "    (provider_spec failAfter) grants s [])",
                  "  intro o ho", "  simp only [id_eq] at ho", "  rw [hs] at ho", "  rw [ho]", "  decide",
                  f"end {name}", ""]
    lines += ["end VerifiedDiff.InitializationFixtures", ""]
    return "\n".join(lines)


def modules(root: Path) -> dict:
    return {"formal/VerifiedDiff/CoordinatorFixtures.lean": render_coordinator(root),
            "formal/VerifiedDiff/InitializationFixtures.lean": render_initialization(root),
            "formal/VerifiedDiff/SlicedFixtures.lean": render_sliced(root),
            "formal/VerifiedDiff/FuelFixtures.lean": render_fuel(root),
            "formal/VerifiedDiff/WorkspaceFixtures.lean": render_workspace(root),
            "formal/VerifiedDiff/Fixtures.lean": render(root),
            "formal/VerifiedDiff/PublicFixtures.lean": render_public(root),
            "formal/VerifiedDiff/NormalizeFixtures.lean": render_normalize(root),
            "formal/VerifiedDiff/Vdp1Fixtures.lean": render_vdp1(root),
            "formal/VerifiedDiff/Vdp1PublicFixtures.lean": render_vdp1_public(root),
            "formal/VerifiedDiff/DiffFixtures.lean": render_diff(root),
            "formal/VerifiedDiff/DiffPublicFixtures.lean": render_diff_public(root),
            "formal/VerifiedDiff/PlanFixtures.lean": render_plan(root),
            "formal/VerifiedDiff/PlanPublicFixtures.lean": render_plan_public(root),
            "formal/VerifiedDiff/EncodingFixtures.lean": render_encoding(root),
            "formal/VerifiedDiff/FinalizedFixtures.lean": render_finalized(root),
            "formal/VerifiedDiff/AdmissionFixtures.lean": render_admission(root)}


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    for path, text in modules(root).items():
        (root / path).write_text(text)
