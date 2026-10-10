import VerifiedDiff.Spec.Edit
namespace VerifiedDiff.Spec
def editCost {Byte : Type} : Edit Byte → Nat
  | .keep _ => 0
  | .delete n => n
  | .insert bytes => bytes.length
def cost {Byte : Type} (edits : List (Edit Byte)) : Nat := (edits.map editCost).sum
end VerifiedDiff.Spec
