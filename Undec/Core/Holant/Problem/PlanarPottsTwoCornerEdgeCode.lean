module

public import Undec.Core.Holant.Problem.PlanarPottsPendantMapCode

/-!
# Inserting an edge at two numbered map corners

Append a paired two-dart edge. Its first dart is spliced immediately after
`first` in the vertex rotation, and its second dart immediately after
`second`. The operation is a total numeric rotation-system construction,
whether or not the two corners lie on the same face. A later theorem must
establish the face condition before using it as a planar gadget.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Numeric rotation table after inserting the two new darts at the
selected old corners. -/
def twoCornerEdgeRotation (code : MapCode)
    (first second : Fin code.dartCount) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart =>
    Equiv.swap
      (pendantOldDart code (code.rotation second))
      (pendantLeafDart code)
      (Equiv.swap
        (pendantOldDart code (code.rotation first))
        (pendantRootDart code)
        (appendedRotation code dart))

/-- The enlarged numbered map code. The old pairing is retained and the
two new darts are paired with one another. -/
def twoCornerEdgeMapCode (code : MapCode)
    (first second : Fin code.dartCount) : MapCode where
  dartCount := code.dartCount + 2
  rotation := twoCornerEdgeRotation code first second
  pairing := appendedPairing code

@[simp]
theorem twoCornerEdgeMapCode_dartCount (code : MapCode)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).dartCount =
      code.dartCount + 2 := rfl

@[simp]
theorem twoCornerEdgeMapCode_rotation (code : MapCode)
    (first second : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    (twoCornerEdgeMapCode code first second).rotation dart =
      twoCornerEdgeRotation code first second dart := rfl

@[simp]
theorem twoCornerEdgeMapCode_pairing (code : MapCode)
    (first second : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    (twoCornerEdgeMapCode code first second).pairing dart =
      appendedPairing code dart := rfl

/-- Two target swaps preserve bijectivity of the old rotation. -/
theorem twoCornerEdgeRotation_bijective (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    Function.Bijective (twoCornerEdgeRotation code first second) := by
  change Function.Bijective
    ((Equiv.swap
        (pendantOldDart code (code.rotation second))
        (pendantLeafDart code)) ∘
      (Equiv.swap
        (pendantOldDart code (code.rotation first))
        (pendantRootDart code)) ∘
        appendedRotation code)
  exact (Equiv.swap _ _).bijective.comp
    ((Equiv.swap _ _).bijective.comp
      (appendedRotation_bijective code hwell))

/-- Every well-formed map remains well formed after the two-corner edge
insertion; planarity is a separate same-face question. -/
theorem twoCornerEdgeMapCode_wellFormed (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).WellFormed :=
  ⟨twoCornerEdgeRotation_bijective code hwell first second,
    appendedPairing_involutive code hwell,
    appendedPairing_fixedPointFree code hwell⟩

private theorem old_ne_root (code : MapCode)
    (dart : Fin code.dartCount) :
    pendantOldDart code dart ≠ pendantRootDart code := by
  intro heq
  have h := congrArg
    (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2)).symm heq
  simp [pendantOldDart, pendantRootDart] at h

private theorem old_ne_leaf (code : MapCode)
    (dart : Fin code.dartCount) :
    pendantOldDart code dart ≠ pendantLeafDart code := by
  intro heq
  have h := congrArg
    (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2)).symm heq
  simp [pendantOldDart, pendantLeafDart] at h

private theorem root_ne_leaf (code : MapCode) :
    pendantRootDart code ≠ pendantLeafDart code := by
  simp [pendantRootDart, pendantLeafDart]

@[simp]
theorem twoCornerEdgeRotation_first (code : MapCode)
    (first second : Fin code.dartCount) :
    twoCornerEdgeRotation code first second (pendantOldDart code first) =
      pendantRootDart code := by
  simp only [twoCornerEdgeRotation, appendedRotation_old,
    Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne
    (old_ne_root code _).symm (root_ne_leaf code)

@[simp]
theorem twoCornerEdgeRotation_second (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hne : first ≠ second) :
    twoCornerEdgeRotation code first second (pendantOldDart code second) =
      pendantLeafDart code := by
  have hrot : code.rotation second ≠ code.rotation first :=
    fun h => hne (hwell.1.1 h.symm)
  simp only [twoCornerEdgeRotation, appendedRotation_old]
  have hinner :
      (Equiv.swap
        (pendantOldDart code (code.rotation first))
        (pendantRootDart code))
          (pendantOldDart code (code.rotation second)) =
        pendantOldDart code (code.rotation second) :=
    Equiv.swap_apply_of_ne_of_ne
      ((Fin.castAdd_injective code.dartCount 2).ne hrot)
      (old_ne_root code _)
  rw [hinner]
  exact Equiv.swap_apply_left _ _

@[simp]
theorem twoCornerEdgeRotation_root (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hne : first ≠ second) :
    twoCornerEdgeRotation code first second (pendantRootDart code) =
      pendantOldDart code (code.rotation first) := by
  have hrot : code.rotation first ≠ code.rotation second :=
    fun h => hne (hwell.1.1 h)
  simp only [twoCornerEdgeRotation, appendedRotation_root,
    Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne
    ((Fin.castAdd_injective code.dartCount 2).ne hrot)
    (old_ne_leaf code _)

@[simp]
theorem twoCornerEdgeRotation_leaf (code : MapCode)
    (first second : Fin code.dartCount) :
    twoCornerEdgeRotation code first second (pendantLeafDart code) =
      pendantOldDart code (code.rotation second) := by
  simp only [twoCornerEdgeRotation, appendedRotation_leaf]
  rw [Equiv.swap_apply_of_ne_of_ne
    (old_ne_leaf code _).symm (root_ne_leaf code).symm]
  exact Equiv.swap_apply_right _ _

/-- Every old rotation arrow outside the two selected corners is
unchanged. -/
theorem twoCornerEdgeRotation_old_other (code : MapCode)
    (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : dart ≠ first) (hsecond : dart ≠ second) :
    twoCornerEdgeRotation code first second
        (pendantOldDart code dart) =
      pendantOldDart code (code.rotation dart) := by
  have hrotFirst : code.rotation dart ≠ code.rotation first :=
    fun h => hfirst (hwell.1.1 h)
  have hrotSecond : code.rotation dart ≠ code.rotation second :=
    fun h => hsecond (hwell.1.1 h)
  simp only [twoCornerEdgeRotation, appendedRotation_old]
  have hinner :
      (Equiv.swap
        (pendantOldDart code (code.rotation first))
        (pendantRootDart code))
          (pendantOldDart code (code.rotation dart)) =
        pendantOldDart code (code.rotation dart) :=
    Equiv.swap_apply_of_ne_of_ne
      ((Fin.castAdd_injective code.dartCount 2).ne hrotFirst)
      (old_ne_root code _)
  rw [hinner]
  exact Equiv.swap_apply_of_ne_of_ne
    ((Fin.castAdd_injective code.dartCount 2).ne hrotSecond)
    (old_ne_leaf code _)

end Undec.Core.Holant.Problem
