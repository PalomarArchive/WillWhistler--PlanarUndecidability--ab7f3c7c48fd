module

public import Undec.Core.Holant.Diagram.CodeBoundaryRelabel
public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Diagram.RawBoundaryReverse

/-!
# Raw/dependent boundary-reversal correspondence

This module proves that total raw boundary reversal is literally the
serialisation of dependent `ShapeCode.reverseBoundary`.  The proof exposes
both representation conventions:

- even/odd attachment tags reflect exactly through `Fin.rev`;
- reversing the raw boundary-flag list is exactly finite enumeration in
  reversed boundary order.

The endpoint is equality of complete raw records, not merely equality after
parsing or denotation.  Parser preservation, effectivity, encoded size,
source preservation, and bit-machine time have separate audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Reflecting a serialised typed attachment agrees exactly with mapping its
boundary component through `Fin.revPerm`. -/
theorem reverseBoundaryAttachment_attachmentCode
    {vertexCount boundaryCount : ℕ}
    (attachment :
      Fin vertexCount ⊕ Fin boundaryCount) :
    reverseBoundaryAttachment boundaryCount
        (attachmentCode attachment) =
      attachmentCode
        (attachment.map id Fin.revPerm) := by
  cases attachment with
  | inl vertex =>
      simp [attachmentCode,
        reverseBoundaryAttachment]
  | inr boundary =>
      change
        (if (2 * boundary.val + 1) % 2 = 1 then
            2 * reverseBoundaryIndex boundaryCount
              ((2 * boundary.val + 1) / 2) + 1
          else
            2 * boundary.val + 1) =
          2 * boundary.rev.val + 1
      rw [ite_eq_left (by omega)]
      have hquotient :
          (2 * boundary.val + 1) / 2 =
            boundary.val := by
        omega
      rw [hquotient,
        reverseBoundaryIndex_eq_finRev
          boundary.isLt]

private theorem reverse_ofFn
    {α : Type*} {count : ℕ}
    (values : Fin count → α) :
    (List.ofFn values).reverse =
      List.ofFn (fun index => values index.rev) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.length_reverse,
      List.length_ofFn] at hleft
    rw [List.getElem_reverse]
    simp only [List.getElem_ofFn]
    apply congrArg values
    apply Fin.ext
    simp only [List.length_ofFn, Fin.rev]
    omega

/-- Serialisation commutes exactly with complete boundary reversal. -/
theorem ofShapeCode_reverseBoundary
    (code : ShapeCode) :
    ofShapeCode code.reverseBoundary =
      (ofShapeCode code).reverseBoundary := by
  unfold ofShapeCode
  unfold ShapeCode.reverseBoundary
  unfold ShapeCode.relabelBoundary
  unfold RawShapeCode.reverseBoundary
  congr 1
  · dsimp only
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext flag
    exact
      (reverseBoundaryAttachment_attachmentCode
        (code.attach flag)).symm
  · dsimp only
    rw [← List.map_reverse,
      reverse_ofFn]
    simp [Fin.revPerm, List.map_ofFn]

end Undec.Core.Holant.Diagram.RawShapeCode
