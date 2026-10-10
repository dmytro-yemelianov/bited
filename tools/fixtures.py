"""Render kernel-checked Lean examples from the fixtures also read by Rust tests."""
from pathlib import Path


def render(root: Path) -> str:
    lines = ["-- Generated from conformance/apply.tsv by tools/fixtures.py.",
             "import VerifiedDiff.Spec.Patch", "", "namespace VerifiedDiff.Fixtures", ""]
    for line in (root / "conformance/apply.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, source, literals, ops, cap, expected, target = line.split()

        def data(value):
            return [] if value == "-" else list(bytes.fromhex(value))

        src, lit, tgt = data(source), data(literals), data(target)
        op_list = []
        for op in [] if ops == "-" else ops.split(","):
            parts = op.split(":")
            ctor = {"K": "keep", "D": "delete", "I": "insert"}[parts[0]]
            op_list.append(".{} {}".format(ctor, " ".join(parts[1:])))
        expr = f"Spec.apply ({src} : List Nat) {lit} [{', '.join(op_list)}] (List.replicate {cap} 204)"
        if expected == "ok":
            final = tgt + [204] * (int(cap) - len(tgt))
            lines.append(f"theorem {name}_outcome : {expr} = (.ok {len(tgt)}, {final}) := by decide")
            lines.append(f"theorem {name}_valid : Spec.ProgramValid ({src} : List Nat) {lit} [{', '.join(op_list)}] {tgt} := by\n  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning{', Spec.toEdit' if op_list else ''}]")
            lines.append(f"theorem {name}_capacity : ({tgt} : List Nat).length ≤ {cap} := by decide")
        else:
            lines.append(f"theorem {name}_outcome : ({expr}).1 = .error .{expected} := by decide")
        lines.append("")
    return "\n".join(lines) + "end VerifiedDiff.Fixtures\n"


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    (root / "formal/VerifiedDiff/Fixtures.lean").write_text(render(root))
