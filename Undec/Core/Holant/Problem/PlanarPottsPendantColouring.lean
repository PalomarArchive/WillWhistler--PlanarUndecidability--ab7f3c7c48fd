module

public import Undec.Core.Holant.Problem.PlanarPottsPendantMapCode
public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Mathlib.Tactic

/-!
# Proper-colouring semantics of the numbered pendant map

The new root dart lies at the chosen old vertex; the other new dart is
a leaf. A proper colouring of the enlarged map is therefore an old
proper colouring and one of the two colours different from the root.
The exact factor is proved for raw well-formed map codes, independently
of the separate planarity-preservation theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Restrict a dart colouring to the original numbered darts. -/
def restrictPendantColour (code : MapCode)
    (colour : Fin (code.dartCount + 2) → Fin 3) :
    Fin code.dartCount → Fin 3 :=
  fun dart => colour (pendantOldDart code dart)

/-- Extend old dart colours and a chosen leaf colour across the new pair.
The root dart copies the colour of the chosen old vertex. -/
def extendPendantColour (code : MapCode) (site : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) (leaf : Fin 3) :
    Fin (code.dartCount + 2) → Fin 3 :=
  fun dart => match finSumFinEquiv.symm dart with
    | .inl prior => old prior
    | .inr fresh => if fresh = 0 then old site else leaf

@[simp]
theorem extendPendantColour_old (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) (dart : Fin code.dartCount) :
    extendPendantColour code site old leaf
      (pendantOldDart code dart) = old dart := by
  simp [extendPendantColour, pendantOldDart]

@[simp]
theorem extendPendantColour_root (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) :
    extendPendantColour code site old leaf
      (pendantRootDart code) = old site := by
  simp [extendPendantColour, pendantRootDart]

@[simp]
theorem extendPendantColour_leaf (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) :
    extendPendantColour code site old leaf
      (pendantLeafDart code) = leaf := by
  simp [extendPendantColour, pendantLeafDart]

/-- Every enlarged colouring function is determined by its old darts and
the two fresh dart values. -/
theorem colour_eq_of_old_root_leaf (code : MapCode)
    {first second : Fin (code.dartCount + 2) → Fin 3}
    (hold : ∀ dart, first (pendantOldDart code dart) =
      second (pendantOldDart code dart))
    (hroot : first (pendantRootDart code) =
      second (pendantRootDart code))
    (hleaf : first (pendantLeafDart code) =
      second (pendantLeafDart code)) :
    first = second := by
  funext dart
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · exact hold old
  · exact hroot
  · exact hleaf

/-- Full local semantic equation for inserting a pendant edge. -/
theorem properThreeColouring_pendant_iff
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount)
    (colour : Fin (code.dartCount + 2) → Fin 3) :
    ProperThreeColouring (pendantMapCode code site) colour ↔
      ProperThreeColouring code (restrictPendantColour code colour) ∧
      colour (pendantRootDart code) =
        colour (pendantOldDart code site) ∧
      colour (pendantLeafDart code) ≠
        colour (pendantRootDart code) := by
  constructor
  · intro hnew
    have hroot : colour (pendantRootDart code) =
        colour (pendantOldDart code site) :=
      by simpa using hnew.1 (pendantOldDart code site)
    refine ⟨⟨?_, ?_⟩, hroot, ?_⟩
    · intro dart
      by_cases hsite : dart = site
      · subst dart
        have hrot := hnew.1 (pendantRootDart code)
        simpa [restrictPendantColour] using hrot.trans hroot
      · have hrot := hnew.1 (pendantOldDart code dart)
        simpa [restrictPendantColour,
          pendantRotation_old_other code hwell site dart hsite]
          using hrot
    · intro dart
      have hpair := hnew.2 (pendantOldDart code dart)
      simpa [restrictPendantColour] using hpair
    · simpa using hnew.2 (pendantRootDart code)
  · rintro ⟨hold, hroot, hleaf⟩
    constructor
    · intro dart
      rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
      · by_cases hsite : old = site
        · subst old
          simpa using hroot
        · simpa [restrictPendantColour,
            pendantRotation_old_other code hwell site old hsite]
            using hold.1 old
      · simpa [restrictPendantColour, hroot] using hold.1 site
      · simp
    · intro dart
      rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
      · simpa [restrictPendantColour] using hold.2 old
      · simpa using hleaf
      · simpa using hleaf.symm

/-- The raw map-colouring space is an old proper colouring plus one of
the two available leaf colours. -/
def pendantProperColouringEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    {colour : Fin (code.dartCount + 2) → Fin 3 //
      ProperThreeColouring (pendantMapCode code site) colour} ≃
      Σ old : {colour : Fin code.dartCount → Fin 3 //
          ProperThreeColouring code colour},
        {leaf : Fin 3 // leaf ≠ old.val site} where
  toFun coloured := by
    have h := (properThreeColouring_pendant_iff
      code hwell site coloured.val).mp coloured.property
    exact ⟨⟨restrictPendantColour code coloured.val, h.1⟩,
      ⟨coloured.val (pendantLeafDart code), by
        simpa [restrictPendantColour, h.2.1] using h.2.2⟩⟩
  invFun data := by
    refine ⟨extendPendantColour code site data.1.val data.2.val, ?_⟩
    apply (properThreeColouring_pendant_iff code hwell site _).mpr
    refine ⟨?_, ?_, ?_⟩
    · have heq : restrictPendantColour code
          (extendPendantColour code site data.1.val data.2.val) =
          data.1.val := by
        funext dart
        simp [restrictPendantColour]
      rw [heq]
      exact data.1.property
    · simp
    · simpa using data.2.property
  left_inv coloured := by
    apply Subtype.ext
    apply colour_eq_of_old_root_leaf code
    · intro dart
      simp [restrictPendantColour]
    · have h := (properThreeColouring_pendant_iff
        code hwell site coloured.val).mp coloured.property
      simpa [restrictPendantColour] using h.2.1.symm
    · simp
  right_inv data := by
    cases data with
    | mk old leaf =>
      apply Sigma.ext
      · apply Subtype.ext
        funext dart
        simp [restrictPendantColour]
      · apply (Subtype.heq_iff_coe_eq (by
          intro x
          simp [restrictPendantColour])).2
        simp

private theorem card_finThree_ne (colour : Fin 3) :
    Fintype.card {other : Fin 3 // other ≠ colour} = 2 := by
  fin_cases colour <;> decide

private theorem sum_indicator_eq_card_subtype
    {α : Type*} [Fintype α] (predicate : α → Prop)
    [DecidablePred predicate] [Fintype {a : α // predicate a}] :
    (∑ a : α, if predicate a then 1 else 0) =
      Fintype.card {a : α // predicate a} := by
  rw [Fintype.card_subtype, Finset.card_filter]

/-- Exact factor two for the executable raw map operation, before
restricting to certified planar inputs. -/
theorem card_properThreeColourings_pendant
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    (∑ colour : Fin (code.dartCount + 2) → Fin 3,
      if ProperThreeColouring (pendantMapCode code site) colour then 1 else 0) =
      2 * (∑ colour : Fin code.dartCount → Fin 3,
        if ProperThreeColouring code colour then 1 else 0) := by
  classical
  letI : Fintype {colour : Fin (code.dartCount + 2) → Fin 3 //
      ProperThreeColouring (pendantMapCode code site) colour} :=
    Subtype.fintype (fun colour : Fin (code.dartCount + 2) → Fin 3 =>
      ProperThreeColouring (pendantMapCode code site) colour)
  letI : Fintype {colour : Fin code.dartCount → Fin 3 //
      ProperThreeColouring code colour} :=
    Subtype.fintype (ProperThreeColouring code)
  have hcard :
      Fintype.card
        {colour : Fin (code.dartCount + 2) → Fin 3 //
          ProperThreeColouring (pendantMapCode code site) colour} =
        2 * Fintype.card
          {colour : Fin code.dartCount → Fin 3 //
            ProperThreeColouring code colour} := by
    rw [Fintype.card_congr (pendantProperColouringEquiv code hwell site)]
    rw [Fintype.card_sigma]
    simp_rw [card_finThree_ne]
    simp [Finset.sum_const, mul_comm]
  calc
    (∑ colour : Fin (code.dartCount + 2) → Fin 3,
        if ProperThreeColouring (pendantMapCode code site) colour
        then 1 else 0) =
        Fintype.card
          {colour : Fin (code.dartCount + 2) → Fin 3 //
            ProperThreeColouring (pendantMapCode code site) colour} := by
      exact sum_indicator_eq_card_subtype
        (fun colour : Fin (code.dartCount + 2) → Fin 3 =>
          ProperThreeColouring (pendantMapCode code site) colour)
    _ = 2 * Fintype.card
          {colour : Fin code.dartCount → Fin 3 //
            ProperThreeColouring code colour} := hcard
    _ = 2 * (∑ colour : Fin code.dartCount → Fin 3,
        if ProperThreeColouring code colour then 1 else 0) := by
      congr 1
      exact (sum_indicator_eq_card_subtype (ProperThreeColouring code)).symm

end Undec.Core.Holant.Problem
