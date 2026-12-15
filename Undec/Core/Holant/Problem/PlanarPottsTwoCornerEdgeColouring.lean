module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeCode
public import Undec.Core.Holant.Problem.PlanarPottsPendantColouring

/-!
# Colouring semantics of a two-corner map edge

The two fresh darts copy the colours of their chosen old corners. Their
new pairing imposes exactly one extra inequality. This is a raw
well-formed-map statement; a same-face premise is separately needed to
turn the enlarged code into a certified plane input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The local semantic equation for the two-corner insertion. -/
theorem properThreeColouring_twoCornerEdge_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (colour : Fin (code.dartCount + 2) → Fin 3) :
    ProperThreeColouring (twoCornerEdgeMapCode code first second) colour ↔
      ProperThreeColouring code (restrictPendantColour code colour) ∧
      colour (pendantRootDart code) =
        colour (pendantOldDart code first) ∧
      colour (pendantLeafDart code) =
        colour (pendantOldDart code second) ∧
      colour (pendantRootDart code) ≠
        colour (pendantLeafDart code) := by
  constructor
  · intro hnew
    have hroot : colour (pendantRootDart code) =
        colour (pendantOldDart code first) := by
      simpa using hnew.1 (pendantOldDart code first)
    have hleaf : colour (pendantLeafDart code) =
        colour (pendantOldDart code second) := by
      simpa [twoCornerEdgeRotation_second code hwell first second hdistinct]
        using hnew.1 (pendantOldDart code second)
    refine ⟨⟨?_, ?_⟩, hroot, hleaf, ?_⟩
    · intro dart
      by_cases hfirst : dart = first
      · subst dart
        have hrot := hnew.1 (pendantRootDart code)
        simpa [restrictPendantColour,
          twoCornerEdgeRotation_root code hwell first second hdistinct]
          using hrot.trans hroot
      · by_cases hsecond : dart = second
        · subst dart
          have hrot := hnew.1 (pendantLeafDart code)
          simpa [restrictPendantColour] using hrot.trans hleaf
        · have hrot := hnew.1 (pendantOldDart code dart)
          simpa [restrictPendantColour,
            twoCornerEdgeRotation_old_other code hwell first second dart
              hfirst hsecond] using hrot
    · intro dart
      have hpair := hnew.2 (pendantOldDart code dart)
      simpa [restrictPendantColour] using hpair
    · simpa using (hnew.2 (pendantRootDart code)).symm
  · rintro ⟨hold, hroot, hleaf, hne⟩
    constructor
    · intro dart
      rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
      · by_cases hfirst : old = first
        · subst old
          simpa using hroot
        · by_cases hsecond : old = second
          · subst old
            simpa [twoCornerEdgeRotation_second code hwell first second
              hdistinct] using hleaf
          · simpa [restrictPendantColour,
              twoCornerEdgeRotation_old_other code hwell first second old
                hfirst hsecond] using hold.1 old
      · simpa [restrictPendantColour,
          twoCornerEdgeRotation_root code hwell first second hdistinct,
          hroot] using hold.1 first
      · simpa [restrictPendantColour, hleaf] using hold.1 second
    · intro dart
      rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
      · simpa [restrictPendantColour] using hold.2 old
      · simpa using hne.symm
      · simpa using hne

/-- The proper-colouring space is precisely the old proper-colouring
space subject to the one new edge inequality. -/
def twoCornerEdgeProperColouringEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    {colour : Fin (code.dartCount + 2) → Fin 3 //
      ProperThreeColouring (twoCornerEdgeMapCode code first second) colour} ≃
      {old : Fin code.dartCount → Fin 3 //
        ProperThreeColouring code old ∧ old first ≠ old second} where
  toFun coloured := by
    have h := (properThreeColouring_twoCornerEdge_iff
      code hwell first second hdistinct coloured.val).mp coloured.property
    refine ⟨restrictPendantColour code coloured.val, h.1, ?_⟩
    intro heq
    apply h.2.2.2
    rw [h.2.1, h.2.2.1]
    exact heq
  invFun old := by
    refine ⟨extendPendantColour code first old.val (old.val second), ?_⟩
    apply (properThreeColouring_twoCornerEdge_iff
      code hwell first second hdistinct _).mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : restrictPendantColour code
          (extendPendantColour code first old.val (old.val second)) =
          old.val := by
        funext dart
        simp [restrictPendantColour]
      rw [heq]
      exact old.property.1
    · simp
    · simp
    · simpa using old.property.2
  left_inv coloured := by
    apply Subtype.ext
    apply colour_eq_of_old_root_leaf code
    · intro dart
      simp [restrictPendantColour]
    · have h := (properThreeColouring_twoCornerEdge_iff
        code hwell first second hdistinct coloured.val).mp coloured.property
      simpa [restrictPendantColour] using h.2.1.symm
    · have h := (properThreeColouring_twoCornerEdge_iff
        code hwell first second hdistinct coloured.val).mp coloured.property
      simpa [restrictPendantColour] using h.2.2.1.symm
  right_inv old := by
    apply Subtype.ext
    funext dart
    simp [restrictPendantColour]

private theorem twoCorner_indicator_eq_card
    {α : Type*} [Fintype α] (predicate : α → Prop)
    [DecidablePred predicate] [Fintype {a : α // predicate a}] :
    (∑ a : α, if predicate a then 1 else 0) =
      Fintype.card {a : α // predicate a} := by
  rw [Fintype.card_subtype, Finset.card_filter]

/-- Exact count for the executable raw edge insertion. It imposes one
inequality and has no hidden internal-colouring multiplier. -/
theorem count_twoCornerEdge
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    (∑ colour : Fin (code.dartCount + 2) → Fin 3,
      if ProperThreeColouring (twoCornerEdgeMapCode code first second) colour
        then 1 else 0) =
      ∑ old : Fin code.dartCount → Fin 3,
        if ProperThreeColouring code old ∧ old first ≠ old second
          then 1 else 0 := by
  classical
  letI : Fintype {colour : Fin (code.dartCount + 2) → Fin 3 //
      ProperThreeColouring (twoCornerEdgeMapCode code first second) colour} :=
    Subtype.fintype (fun colour : Fin (code.dartCount + 2) → Fin 3 =>
      ProperThreeColouring (twoCornerEdgeMapCode code first second) colour)
  letI : Fintype {old : Fin code.dartCount → Fin 3 //
      ProperThreeColouring code old ∧ old first ≠ old second} :=
    Subtype.fintype (fun old : Fin code.dartCount → Fin 3 =>
      ProperThreeColouring code old ∧ old first ≠ old second)
  calc
    _ = Fintype.card
        {colour : Fin (code.dartCount + 2) → Fin 3 //
          ProperThreeColouring (twoCornerEdgeMapCode code first second)
            colour} := by
      exact twoCorner_indicator_eq_card
        (fun colour : Fin (code.dartCount + 2) → Fin 3 =>
          ProperThreeColouring
            (twoCornerEdgeMapCode code first second) colour)
    _ = Fintype.card
        {old : Fin code.dartCount → Fin 3 //
          ProperThreeColouring code old ∧ old first ≠ old second} :=
      Fintype.card_congr
        (twoCornerEdgeProperColouringEquiv code hwell first second hdistinct)
    _ = _ := (twoCorner_indicator_eq_card
      (fun old : Fin code.dartCount → Fin 3 =>
        ProperThreeColouring code old ∧ old first ≠ old second)).symm

/-- When the selected vertices are already forced to different colours,
inserting the edge preserves the proper-colouring count exactly. -/
theorem count_twoCornerEdge_of_forced
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (hforced : ∀ old, ProperThreeColouring code old →
      old first ≠ old second) :
    (∑ colour : Fin (code.dartCount + 2) → Fin 3,
      if ProperThreeColouring (twoCornerEdgeMapCode code first second) colour
        then 1 else 0) =
      ∑ old : Fin code.dartCount → Fin 3,
        if ProperThreeColouring code old then 1 else 0 := by
  rw [count_twoCornerEdge code hwell first second hdistinct]
  apply Finset.sum_congr rfl
  intro old _
  by_cases hproper : ProperThreeColouring code old
  · simp [hproper, hforced old hproper]
  · simp [hproper]

end Undec.Core.Holant.Problem
