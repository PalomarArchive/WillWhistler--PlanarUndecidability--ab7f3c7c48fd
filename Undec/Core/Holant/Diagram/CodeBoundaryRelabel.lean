module

public import Undec.Core.Holant.Diagram.Code
public import Mathlib.Data.Fin.Rev

/-!
# Boundary relabelling of dependent shape codes

An equivalence of the canonical finite boundary changes only boundary names:
pairing, vertices, ordered tensor ports, and circles are retained; boundary
attachments are transported covariantly and the boundary-flag table is
transported contravariantly.

The special case `reverseBoundary` is the explicit orientation operation
needed when an open gadget is inserted into a deleted vertex disc.  Semantic
evaluation is proved separately in `CodeBoundaryRelabelDenotation`.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Relabel the complete ordered boundary of a dependent shape along a
permutation. -/
def relabelBoundary
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    ShapeCode where
  flagCount := code.flagCount
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach := fun flag =>
    (code.attach flag).map id permutation
  pairing := code.pairing
  arity := code.arity
  portFlag := code.portFlag
  boundaryFlag := fun boundary =>
    code.boundaryFlag (permutation.symm boundary)
  circles := code.circles

@[simp]
theorem relabelBoundary_flagCount
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).flagCount =
      code.flagCount :=
  rfl

@[simp]
theorem relabelBoundary_vertexCount
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).vertexCount =
      code.vertexCount :=
  rfl

@[simp]
theorem relabelBoundary_boundaryCount
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).boundaryCount =
      code.boundaryCount :=
  rfl

@[simp]
theorem relabelBoundary_attach
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount))
    (flag : Fin code.flagCount) :
    (code.relabelBoundary permutation).attach flag =
      (code.attach flag).map id permutation :=
  rfl

@[simp]
theorem relabelBoundary_pairing
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount))
    (flag : Fin code.flagCount) :
    (code.relabelBoundary permutation).pairing flag =
      code.pairing flag :=
  rfl

@[simp]
theorem relabelBoundary_arity
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount))
    (vertex : Fin code.vertexCount) :
    (code.relabelBoundary permutation).arity vertex =
      code.arity vertex :=
  rfl

@[simp]
theorem relabelBoundary_portFlag
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount))
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    (code.relabelBoundary permutation).portFlag
        vertex port =
      code.portFlag vertex port :=
  rfl

@[simp]
theorem relabelBoundary_boundaryFlag
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount))
    (boundary : Fin code.boundaryCount) :
    (code.relabelBoundary permutation).boundaryFlag
        boundary =
      code.boundaryFlag (permutation.symm boundary) :=
  rfl

@[simp]
theorem relabelBoundary_circles
    (code : ShapeCode)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).circles =
      code.circles :=
  rfl

/-- Boundary relabelling preserves the complete shape invariant. -/
theorem relabelBoundary_wellFormed
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (permutation :
      Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).WellFormed := by
  constructor
  · exact hwellFormed.pairing_involutive
  · exact hwellFormed.pairing_fixedPointFree
  · intro vertex port
    change Fin code.vertexCount at vertex
    change Fin (code.arity vertex) at port
    change
      (code.attach
        (code.portFlag vertex port)).map
          id permutation =
        Sum.inl vertex
    rw [hwellFormed.attach_portFlag]
    rfl
  · exact hwellFormed.portFlag_injective
  · intro vertex flag hattach
    change Fin code.vertexCount at vertex
    change Fin code.flagCount at flag
    change
      (code.attach flag).map id permutation =
        Sum.inl vertex at hattach
    change
      ∃ port, code.portFlag vertex port = flag
    cases hold : code.attach flag with
    | inl oldVertex =>
        rw [hold] at hattach
        simp only [Sum.map_inl, Sum.inl.injEq] at hattach
        simp only [id_eq] at hattach
        subst oldVertex
        exact
          hwellFormed.portFlag_complete
            vertex flag hold
    | inr oldBoundary =>
        rw [hold] at hattach
        exact (Sum.inr_ne_inl hattach).elim
  · intro boundary
    change Fin code.boundaryCount at boundary
    change
      (code.attach
        (code.boundaryFlag
          (permutation.symm boundary))).map
          id permutation =
        Sum.inr boundary
    rw [hwellFormed.attach_boundaryFlag]
    simp
  · intro boundary flag hattach
    change Fin code.boundaryCount at boundary
    change Fin code.flagCount at flag
    change
      (code.attach flag).map id permutation =
        Sum.inr boundary at hattach
    change
      flag =
        code.boundaryFlag
          (permutation.symm boundary)
    cases hold : code.attach flag with
    | inl oldVertex =>
        rw [hold] at hattach
        exact (Sum.inl_ne_inr hattach).elim
    | inr oldBoundary =>
        rw [hold] at hattach
        simp only [Sum.map_inr, Sum.inr.injEq] at hattach
        have holdBoundary :
            oldBoundary =
              permutation.symm boundary := by
          apply permutation.injective
          simpa using hattach
        subst oldBoundary
        exact
          hwellFormed.boundaryFlag_complete
            (permutation.symm boundary)
            flag hold

/-- Reverse the complete boundary order. -/
def reverseBoundary (code : ShapeCode) :
    ShapeCode :=
  code.relabelBoundary Fin.revPerm

@[simp]
theorem reverseBoundary_boundaryFlag
    (code : ShapeCode)
    (boundary : Fin code.boundaryCount) :
    code.reverseBoundary.boundaryFlag boundary =
      code.boundaryFlag boundary.rev := by
  simp [reverseBoundary, Fin.revPerm]

/-- Reversing the boundary preserves the complete shape invariant. -/
theorem reverseBoundary_wellFormed
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    code.reverseBoundary.WellFormed :=
  code.relabelBoundary_wellFormed
    hwellFormed Fin.revPerm

/-- Relabelling twice is relabelling by the composite permutation. -/
theorem relabelBoundary_relabelBoundary
    (code : ShapeCode)
    (first :
      Equiv.Perm (Fin code.boundaryCount))
    (second :
      Equiv.Perm
        (Fin (code.relabelBoundary first).boundaryCount)) :
    (code.relabelBoundary first).relabelBoundary second =
      code.relabelBoundary (first.trans second) := by
  unfold relabelBoundary
  congr
  · funext flag
    change
      Sum.map id second
          (Sum.map id first (code.attach flag)) =
        Sum.map id (first.trans second)
          (code.attach flag)
    cases hentry : code.attach flag <;> rfl

/-- Reversing the complete boundary order twice recovers the original
shape. -/
@[simp]
theorem reverseBoundary_reverseBoundary
    (code : ShapeCode) :
    code.reverseBoundary.reverseBoundary = code := by
  unfold reverseBoundary relabelBoundary
  congr
  · funext flag
    change
      Sum.map id Fin.revPerm
          (Sum.map id Fin.revPerm
            (code.attach flag)) =
        code.attach flag
    cases hentry : code.attach flag with
    | inl vertex =>
        rfl
    | inr boundary =>
        change
          Sum.inr (boundary.rev.rev) =
            Sum.inr boundary
        rw [Fin.rev_rev]
  · funext boundary
    change
      code.boundaryFlag (boundary.rev.rev) =
        code.boundaryFlag boundary
    rw [Fin.rev_rev]

end Undec.Core.Holant.Diagram.ShapeCode
