"""Render kernel-checked Lean examples from the fixtures also read by Rust tests."""
from pathlib import Path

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
             "open Aeneas Aeneas.Std Result WP VerifiedDiffRust",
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


def modules(root: Path) -> dict:
    return {"formal/VerifiedDiff/Fixtures.lean": render(root),
            "formal/VerifiedDiff/PublicFixtures.lean": render_public(root)}


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    for path, text in modules(root).items():
        (root / path).write_text(text)
