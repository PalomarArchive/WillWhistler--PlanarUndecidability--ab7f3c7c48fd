module

public import Undec.Core.Holant.Problem.PlanarPottsParallelThickenAll

/-!
# Colourings of a public parallel-edge insertion

The new paired darts are in the same two vertex-rotation orbits as
the ends of the old paired edge. This includes a loop, where the two
selected corners can coincide.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

def restrictParallelColour (code : MapCode) {q : ℕ}
    (colour : Fin (code.dartCount + 2) → Fin q) :
    Fin code.dartCount → Fin q :=
  fun dart => colour (pendantOldDart code dart)

def extendParallelColour (code : MapCode) {q : ℕ}
    (first second : Fin code.dartCount)
    (old : Fin code.dartCount → Fin q) :
    Fin (code.dartCount + 2) → Fin q :=
  fun dart => match finSumFinEquiv.symm dart with
    | .inl prior => old prior
    | .inr fresh => if fresh = 0 then old first else old second

@[simp] theorem extendParallelColour_old (code : MapCode) {q : ℕ}
    (first second dart : Fin code.dartCount)
    (old : Fin code.dartCount → Fin q) :
    extendParallelColour code first second old (pendantOldDart code dart) =
      old dart := by
  simp [extendParallelColour, pendantOldDart]

@[simp] theorem extendParallelColour_root (code : MapCode) {q : ℕ}
    (first second : Fin code.dartCount)
    (old : Fin code.dartCount → Fin q) :
    extendParallelColour code first second old (pendantRootDart code) =
      old first := by
  simp [extendParallelColour, pendantRootDart]

@[simp] theorem extendParallelColour_leaf (code : MapCode) {q : ℕ}
    (first second : Fin code.dartCount)
    (old : Fin code.dartCount → Fin q) :
    extendParallelColour code first second old (pendantLeafDart code) =
      old second := by
  simp [extendParallelColour, pendantLeafDart]

/-- At an equal pair of corners, the first inserted dart rotates to the
second inserted dart before rejoining the old cycle. -/
theorem twoCornerEdgeRotation_root_same (code : MapCode)
    (site : Fin code.dartCount) :
    twoCornerEdgeRotation code site site (pendantRootDart code) =
      pendantLeafDart code := by
  simp [twoCornerEdgeRotation, appendedRotation_root]

/-- Rotation-compatible colourings of the enlarged map correspond
exactly to rotation-compatible colourings of the old map. -/
theorem parallelColour_compatible_iff
    (code : MapCode) (hwell : code.WellFormed) {q : ℕ}
    (first second : Fin code.dartCount)
    (colour : Fin (code.dartCount + 2) → Fin q) :
    (∀ dart, colour
        ((twoCornerEdgeMapCode code first second).rotation dart) =
          colour dart) ↔
      (∀ dart, (restrictParallelColour code colour)
          (code.rotation dart) =
            (restrictParallelColour code colour) dart) ∧
        colour (pendantRootDart code) =
          colour (pendantOldDart code first) ∧
        colour (pendantLeafDart code) =
          colour (pendantOldDart code second) := by
  constructor
  · intro hnew
    have hroot : colour (pendantRootDart code) =
        colour (pendantOldDart code first) := by
      simpa using hnew (pendantOldDart code first)
    have hleaf : colour (pendantLeafDart code) =
        colour (pendantOldDart code second) := by
      by_cases heq : first = second
      · subst second
        have hmid := hnew (pendantRootDart code)
        simpa [twoCornerEdgeRotation_root_same] using hmid.trans hroot
      · simpa [twoCornerEdgeRotation_second code hwell first second heq]
          using hnew (pendantOldDart code second)
    refine ⟨?_, hroot, hleaf⟩
    intro dart
    by_cases heq : first = second
    · subst second
      by_cases hdart : dart = first
      · subst dart
        have hrot := hnew (pendantLeafDart code)
        simpa [restrictParallelColour, hroot,
          twoCornerEdgeRotation_leaf] using hrot.trans hleaf
      · have hrot := hnew (pendantOldDart code dart)
        simpa [restrictParallelColour,
          twoCornerEdgeRotation_old_other code hwell first first dart
            hdart hdart] using hrot
    · by_cases hfirst : dart = first
      · subst dart
        have hrot := hnew (pendantRootDart code)
        simpa [restrictParallelColour,
          twoCornerEdgeRotation_root code hwell first second heq]
          using hrot.trans hroot
      · by_cases hsecond : dart = second
        · subst dart
          have hrot := hnew (pendantLeafDart code)
          simpa [restrictParallelColour,
            twoCornerEdgeRotation_leaf] using hrot.trans hleaf
        · have hrot := hnew (pendantOldDart code dart)
          simpa [restrictParallelColour,
            twoCornerEdgeRotation_old_other code hwell first second dart
              hfirst hsecond] using hrot
  · rintro ⟨hold, hroot, hleaf⟩ dart
    rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
    · by_cases heq : first = second
      · subst second
        by_cases hfirst : old = first
        · subst old
          simpa using hroot
        · simpa [restrictParallelColour,
            twoCornerEdgeRotation_old_other code hwell first first old
              hfirst hfirst] using hold old
      · by_cases hfirst : old = first
        · subst old
          simpa using hroot
        · by_cases hsecond : old = second
          · subst old
            simpa [twoCornerEdgeRotation_second code hwell first second heq]
              using hleaf
          · simpa [restrictParallelColour,
              twoCornerEdgeRotation_old_other code hwell first second old
                hfirst hsecond] using hold old
    · by_cases heq : first = second
      · subst second
        simpa [twoCornerEdgeRotation_root_same, hroot] using hleaf
      · simpa [restrictParallelColour,
          twoCornerEdgeRotation_root code hwell first second heq,
          hroot] using hold first
    · simpa [restrictParallelColour, hleaf,
        twoCornerEdgeRotation_leaf] using hold second

/-- All enlarged dart functions split into old values and the two
fresh values, without imposing rotation compatibility. -/
def parallelFunctionEquiv (code : MapCode) (q : ℕ) :
    (Fin (code.dartCount + 2) → Fin q) ≃
      (Fin code.dartCount → Fin q) × Fin q × Fin q where
  toFun colour :=
    (restrictParallelColour code colour,
      colour (pendantRootDart code), colour (pendantLeafDart code))
  invFun data := fun dart =>
    match finSumFinEquiv.symm dart with
    | .inl prior => data.1 prior
    | .inr fresh => if fresh = 0 then data.2.1 else data.2.2
  left_inv colour := by
    funext dart
    rcases pendantDart_cases code dart with ⟨prior, rfl⟩ | rfl | rfl
    · simp [restrictParallelColour, pendantOldDart]
    · simp [pendantRootDart]
    · simp [pendantLeafDart]
  right_inv data := by
    rcases data with ⟨old, root, leaf⟩
    apply Prod.ext
    · funext dart
      simp [restrictParallelColour, pendantOldDart]
    · simp [pendantRootDart, pendantLeafDart]

/-- No additional choice of a vertex colour is created by a parallel
edge insertion. -/
noncomputable def parallelColouringEquiv
    (code : MapCode) (hwell : code.WellFormed) {q : ℕ}
    (first second : Fin code.dartCount) :
    {colour : Fin (code.dartCount + 2) → Fin q //
      ∀ dart, colour
        ((twoCornerEdgeMapCode code first second).rotation dart) =
          colour dart} ≃
    {old : Fin code.dartCount → Fin q //
      ∀ dart, old (code.rotation dart) = old dart} where
  toFun colour :=
    ⟨restrictParallelColour code colour.val,
      ((parallelColour_compatible_iff code hwell first second colour.val).mp
        colour.property).1⟩
  invFun old := by
    refine ⟨extendParallelColour code first second old.val, ?_⟩
    apply (parallelColour_compatible_iff code hwell first second _).mpr
    refine ⟨?_, ?_, ?_⟩
    · simpa [restrictParallelColour] using old.property
    · simp
    · simp
  left_inv colour := by
    apply Subtype.ext
    funext dart
    rcases pendantDart_cases code dart with ⟨prior, rfl⟩ | rfl | rfl
    · simp [restrictParallelColour]
    · have h := ((parallelColour_compatible_iff code hwell first second
        colour.val).mp colour.property).2.1
      simpa [restrictParallelColour] using h.symm
    · have h := ((parallelColour_compatible_iff code hwell first second
        colour.val).mp colour.property).2.2
      simpa [restrictParallelColour] using h.symm
  right_inv old := by
    apply Subtype.ext
    funext dart
    simp [restrictParallelColour]

end Undec.Core.Holant.Problem
