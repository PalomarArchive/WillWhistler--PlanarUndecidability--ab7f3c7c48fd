module

public import Undec.Core.Holant.Diagram.RawEncoding

/-!
# Total raw boundary reversal

This module reverses the complete boundary order of unchecked natural-number
shape tables.  It is a proof-free total operation on malformed as well as
valid records:

- in-range boundary attachment labels are reflected through the declared
  boundary count;
- out-of-range attachment labels are retained verbatim;
- the boundary-flag row is reversed;
- every internal table and scalar count is retained.

The guarded reflection makes the operation involutive on every raw record,
not merely after validation.  Dependent correspondence, parser preservation,
effectivity, representation size, oriented substitution, source
preservation, and bit-machine time have separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Reflect an in-range numeric boundary position and retain an out-of-range
position unchanged. -/
def reverseBoundaryIndex
    (boundaryCount boundary : ℕ) : ℕ :=
  if boundary < boundaryCount then
    boundaryCount - 1 - boundary
  else
    boundary

/-- In-range reflection remains in range. -/
theorem reverseBoundaryIndex_lt
    {boundaryCount boundary : ℕ}
    (hboundary : boundary < boundaryCount) :
    reverseBoundaryIndex boundaryCount boundary <
      boundaryCount := by
  simp only [reverseBoundaryIndex, ite_eq_left hboundary]
  omega

/-- Guarded boundary reflection is an involution on every natural-number
input. -/
@[simp]
theorem reverseBoundaryIndex_reverseBoundaryIndex
    (boundaryCount boundary : ℕ) :
    reverseBoundaryIndex boundaryCount
        (reverseBoundaryIndex boundaryCount boundary) =
      boundary := by
  by_cases hboundary : boundary < boundaryCount
  ·
    have hreflected :
        boundaryCount - 1 - boundary <
          boundaryCount := by
      omega
    simp [reverseBoundaryIndex,
      hboundary, hreflected]
    omega
  · simp [reverseBoundaryIndex, hboundary]

/-- Numeric reflection agrees with `Fin.rev` on an in-range position. -/
theorem reverseBoundaryIndex_eq_finRev
    {boundaryCount boundary : ℕ}
    (hboundary : boundary < boundaryCount) :
    reverseBoundaryIndex boundaryCount boundary =
      (⟨boundary, hboundary⟩ :
        Fin boundaryCount).rev.val := by
  simp [reverseBoundaryIndex, hboundary, Fin.rev]
  omega

/-- Reverse the boundary label of one encoded attachment.  Even internal
vertex tags are unchanged; odd boundary tags use guarded reflection. -/
def reverseBoundaryAttachment
    (boundaryCount entry : ℕ) : ℕ :=
  if entry % 2 = 1 then
    2 * reverseBoundaryIndex boundaryCount
      (entry / 2) + 1
  else
    entry

/-- Reversing an encoded attachment twice recovers it, including malformed
out-of-range boundary tags. -/
@[simp]
theorem reverseBoundaryAttachment_reverseBoundaryAttachment
    (boundaryCount entry : ℕ) :
    reverseBoundaryAttachment boundaryCount
        (reverseBoundaryAttachment boundaryCount entry) =
      entry := by
  by_cases hboundary : entry % 2 = 1
  · have hfirst :
        reverseBoundaryAttachment boundaryCount entry =
          2 * reverseBoundaryIndex boundaryCount
            (entry / 2) + 1 := by
      simp [reverseBoundaryAttachment, hboundary]
    rw [hfirst]
    have hodd :
        (2 * reverseBoundaryIndex boundaryCount
            (entry / 2) + 1) % 2 = 1 := by
      omega
    have hquotient :
        (2 * reverseBoundaryIndex boundaryCount
            (entry / 2) + 1) / 2 =
          reverseBoundaryIndex boundaryCount
            (entry / 2) := by
      omega
    rw [reverseBoundaryAttachment,
      ite_eq_left hodd, hquotient,
      reverseBoundaryIndex_reverseBoundaryIndex]
    omega
  · have hfirst :
        reverseBoundaryAttachment boundaryCount entry =
          entry := by
      simp [reverseBoundaryAttachment, hboundary]
    rw [hfirst, hfirst]

/-- Reverse the complete boundary of unchecked raw shape tables. -/
def reverseBoundary (code : RawShapeCode) :
    RawShapeCode where
  flagCount := code.flagCount
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach :=
    code.attach.map
      (reverseBoundaryAttachment code.boundaryCount)
  pairing := code.pairing
  arity := code.arity
  portFlag := code.portFlag
  boundaryFlag := code.boundaryFlag.reverse
  circles := code.circles

@[simp]
theorem reverseBoundary_flagCount
    (code : RawShapeCode) :
    code.reverseBoundary.flagCount =
      code.flagCount :=
  rfl

@[simp]
theorem reverseBoundary_vertexCount
    (code : RawShapeCode) :
    code.reverseBoundary.vertexCount =
      code.vertexCount :=
  rfl

@[simp]
theorem reverseBoundary_boundaryCount
    (code : RawShapeCode) :
    code.reverseBoundary.boundaryCount =
      code.boundaryCount :=
  rfl

@[simp]
theorem reverseBoundary_attach
    (code : RawShapeCode) :
    code.reverseBoundary.attach =
      code.attach.map
        (reverseBoundaryAttachment
          code.boundaryCount) :=
  rfl

@[simp]
theorem reverseBoundary_pairing
    (code : RawShapeCode) :
    code.reverseBoundary.pairing =
      code.pairing :=
  rfl

@[simp]
theorem reverseBoundary_arity
    (code : RawShapeCode) :
    code.reverseBoundary.arity =
      code.arity :=
  rfl

@[simp]
theorem reverseBoundary_portFlag
    (code : RawShapeCode) :
    code.reverseBoundary.portFlag =
      code.portFlag :=
  rfl

@[simp]
theorem reverseBoundary_boundaryFlag
    (code : RawShapeCode) :
    code.reverseBoundary.boundaryFlag =
      code.boundaryFlag.reverse :=
  rfl

@[simp]
theorem reverseBoundary_circles
    (code : RawShapeCode) :
    code.reverseBoundary.circles =
      code.circles :=
  rfl

/-- Raw boundary reversal preserves the exact number of represented scalar
and table entries. -/
@[simp]
theorem reverseBoundary_itemCount
    (code : RawShapeCode) :
    code.reverseBoundary.itemCount =
      code.itemCount := by
  simp [itemCount]

/-- Raw boundary reversal preserves the number of outer serialisation
rows. -/
@[simp]
theorem reverseBoundary_serialise_length
    (code : RawShapeCode) :
    code.reverseBoundary.serialise.length =
      code.serialise.length := by
  simp

/-- Reversing a raw boundary twice recovers every field of the original
record, including malformed table entries. -/
@[simp]
theorem reverseBoundary_reverseBoundary
    (code : RawShapeCode) :
    code.reverseBoundary.reverseBoundary =
      code := by
  cases code
  simp [reverseBoundary, Function.comp_def]

end Undec.Core.Holant.Diagram.RawShapeCode
