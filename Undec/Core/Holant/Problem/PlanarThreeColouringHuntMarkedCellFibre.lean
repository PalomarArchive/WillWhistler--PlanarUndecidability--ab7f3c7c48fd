module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntMarkedCellColour
public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntWeakCrossoverPhysicalFibre
public import Mathlib.Tactic

/-!
# The marked cell has the same fixed-boundary multiplicity

The added edge is uniquely determined by the unmarked crossover's
west and north colours. This file transfers fixed-boundary counts to
the unmarked box, subject exactly to the source-edge inequality.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def huntMarkedEdgeExtend (colour : Fin 64 → Fin 3) :
    Fin 2 → Fin 3 := ![colour 0, colour 10]

def huntMarkedColourExtend (colour : Fin 64 → Fin 3) :
    Fin 66 → Fin 3 :=
  (disjointSumColourEquiv huntWeakCrossoverCode
    huntMarkedEdgeCode (Fin 3)).symm
      (colour, huntMarkedEdgeExtend colour)

theorem huntMarkedCellSplitColour_extend
    (colour : Fin 64 → Fin 3) :
    huntMarkedCellSplitColour (huntMarkedColourExtend colour) =
      (colour, huntMarkedEdgeExtend colour) :=
  Equiv.apply_symm_apply _ _

theorem huntMarkedColourExtend_proper_iff
    (colour : Fin 64 → Fin 3) :
    ProperThreeColouring huntMarkedCellCode
      (huntMarkedColourExtend colour) ↔
        ProperThreeColouring huntWeakCrossoverCode colour ∧
          colour 0 ≠ colour 10 := by
  rw [huntMarkedCell_colour_iff,
    huntMarkedCellSplitColour_extend]
  simp [huntMarkedEdgeExtend]

theorem huntMarkedCell_portColour
    (colour : Fin 66 → Fin 3)
    (hproper : ProperThreeColouring huntMarkedCellCode colour)
    (index : Fin 4) :
    colour (huntMarkedCellPort index) =
      (huntMarkedCellSplitColour colour).1
        (huntWeakCrossoverPort index) := by
  fin_cases index
  · have hrot := hproper.1 (64 : Fin 66)
    change colour (0 : Fin 66) = colour 64 at hrot
    exact hrot.symm
  · rfl
  · rfl
  · rfl

theorem huntMarkedColourExtend_port
    (colour : Fin 64 → Fin 3)
    (hproper : ProperThreeColouring huntWeakCrossoverCode colour)
    (hneq : colour 0 ≠ colour 10)
    (index : Fin 4) :
    huntMarkedColourExtend colour (huntMarkedCellPort index) =
      colour (huntWeakCrossoverPort index) := by
  simpa only [huntMarkedCellSplitColour_extend] using
    huntMarkedCell_portColour (huntMarkedColourExtend colour)
      ((huntMarkedColourExtend_proper_iff colour).mpr
        ⟨hproper, hneq⟩) index

theorem huntMarkedColourExtend_retract
    (colour : Fin 66 → Fin 3)
    (hproper : ProperThreeColouring huntMarkedCellCode colour) :
    huntMarkedColourExtend
      (huntMarkedCellSplitColour colour).1 = colour := by
  let split := disjointSumColourEquiv huntWeakCrossoverCode
    huntMarkedEdgeCode (Fin 3)
  let pair := huntMarkedCellSplitColour colour
  obtain ⟨_, _, hwest, hnorth⟩ :=
    (huntMarkedCell_colour_iff colour).mp hproper
  have hedge : pair.2 = huntMarkedEdgeExtend pair.1 := by
    funext dart
    fin_cases dart
    · exact hwest
    · exact hnorth
  have hpair :
      (pair.1, huntMarkedEdgeExtend pair.1) = pair :=
    Prod.ext rfl hedge.symm
  have heq := congrArg split.symm hpair
  have hret : split.symm pair = colour :=
    Equiv.symm_apply_apply split colour
  exact heq.trans hret

def HuntUnmarkedBoundaryFibre (boundary : Fin 4 → Fin 3) :=
  {colour : Fin 64 → Fin 3 //
    ProperThreeColouring huntWeakCrossoverCode colour ∧
      ∀ index : Fin 4,
        colour (huntWeakCrossoverPort index) = boundary index}

def HuntMarkedBoundaryFibre (boundary : Fin 4 → Fin 3) :=
  {colour : Fin 66 → Fin 3 //
    ProperThreeColouring huntMarkedCellCode colour ∧
      ∀ index : Fin 4,
        colour (huntMarkedCellPort index) = boundary index}

/-- Forget the uniquely forced inequality edge, or reconstruct it
from the west and north terminal colours. -/
def huntMarkedBoundaryEquivUnmarked
    (boundary : Fin 4 → Fin 3)
    (hneq : boundary 0 ≠ boundary 1) :
    HuntMarkedBoundaryFibre boundary ≃
      HuntUnmarkedBoundaryFibre boundary where
  toFun marked := by
    refine ⟨(huntMarkedCellSplitColour marked.1).1, ?_⟩
    constructor
    · exact ((huntMarkedCell_colour_iff marked.1).mp marked.2.1).1
    · intro index
      calc
        (huntMarkedCellSplitColour marked.1).1
            (huntWeakCrossoverPort index) =
          marked.1 (huntMarkedCellPort index) :=
            (huntMarkedCell_portColour marked.1 marked.2.1 index).symm
        _ = boundary index := marked.2.2 index
  invFun unmarked := by
    let colour := huntMarkedColourExtend unmarked.1
    have hwest := unmarked.2.2 (0 : Fin 4)
    have hnorth := unmarked.2.2 (1 : Fin 4)
    change unmarked.1 0 = boundary 0 at hwest
    change unmarked.1 10 = boundary 1 at hnorth
    have hcolourNe : unmarked.1 0 ≠ unmarked.1 10 := by
      intro heq
      exact hneq (hwest.symm.trans (heq.trans hnorth))
    have hproper : ProperThreeColouring huntMarkedCellCode colour :=
      (huntMarkedColourExtend_proper_iff unmarked.1).mpr
        ⟨unmarked.2.1, hcolourNe⟩
    refine ⟨colour, hproper, ?_⟩
    intro index
    exact (huntMarkedColourExtend_port unmarked.1
      unmarked.2.1 hcolourNe index).trans (unmarked.2.2 index)
  left_inv marked := by
    apply Subtype.ext
    exact huntMarkedColourExtend_retract marked.1 marked.2.1
  right_inv unmarked := by
    apply Subtype.ext
    exact congrArg Prod.fst
      (huntMarkedCellSplitColour_extend unmarked.1)

/-- The marked physical cell has precisely the unmarked box's fibre
when the two source wire colours differ; otherwise its fibre is empty. -/
theorem huntMarkedBoundaryFibre_card
    (boundary : Fin 4 → Fin 3) :
    Nat.card (HuntMarkedBoundaryFibre boundary) =
      if boundary 0 ≠ boundary 1 then
        Nat.card (HuntUnmarkedBoundaryFibre boundary) else 0 := by
  classical
  by_cases hneq : boundary 0 ≠ boundary 1
  · rw [ite_eq_left hneq]
    exact Nat.card_congr (huntMarkedBoundaryEquivUnmarked boundary hneq)
  · letI : Fintype (HuntMarkedBoundaryFibre boundary) := by
      unfold HuntMarkedBoundaryFibre
      infer_instance
    rw [ite_eq_right hneq, Nat.card_eq_fintype_card]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun marked => hneq ?_⟩
    have hcolour := (huntMarkedCell_colour_iff marked.1).mp marked.2.1
    have hwest := marked.2.2 (0 : Fin 4)
    have hnorth := marked.2.2 (1 : Fin 4)
    have hx := huntMarkedCell_portColour marked.1 marked.2.1 (0 : Fin 4)
    have hy := huntMarkedCell_portColour marked.1 marked.2.1 (1 : Fin 4)
    change marked.1 64 = boundary 0 at hwest
    change marked.1 10 = boundary 1 at hnorth
    change marked.1 64 = (huntMarkedCellSplitColour marked.1).1 0 at hx
    change marked.1 10 = (huntMarkedCellSplitColour marked.1).1 10 at hy
    exact fun h => hcolour.2.1
      (hx.symm.trans (hwest.trans (h.trans (hnorth.symm.trans hy))))


open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- The four listed darts are on the certified exterior face of the
marked planar cell, in west, north, east, south cyclic order. -/
def HuntMarkedPhysicalBoundaryFibre (x y xp yp : Fin 3) :=
  {colour : Fin 66 → Fin 3 //
    ProperThreeColouring huntMarkedCellCode colour ∧
      colour 64 = x ∧ colour 10 = y ∧
      colour 18 = xp ∧ colour 22 = yp}

noncomputable instance (x y xp yp : Fin 3) :
    Fintype (HuntMarkedPhysicalBoundaryFibre x y xp yp) := by
  classical exact Subtype.fintype _

private theorem huntMarked_split_west (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).2 0 = colour 64 := by rfl

private theorem huntMarked_split_north (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 10 = colour 10 := by rfl

private theorem huntMarked_split_east (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 18 = colour 18 := by rfl

private theorem huntMarked_split_south (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 22 = colour 22 := by rfl

private def huntMarkedEdgeColour (x y : Fin 3) : Fin 2 → Fin 3 := ![x,y]

/-- For distinct input colours, restriction to the old 64 darts is a
bijection of fixed-boundary proper colourings. -/
@[no_expose]
def huntMarkedPhysicalBoundaryFibreEquiv (x y xp yp : Fin 3)
    (hxy : x ≠ y) :
    HuntMarkedPhysicalBoundaryFibre x y xp yp ≃
      HuntWeakPhysicalBoundaryFibre x y xp yp where
  toFun c := by
    obtain ⟨colour, hproper, hx, hy, hxp, hyp⟩ := c
    let pair := huntMarkedCellSplitColour colour
    have h := (huntMarkedCell_colour_iff colour).mp hproper
    have hfirst : pair.1 0 = x := by
      calc
        pair.1 0 = pair.2 0 := h.2.2.1.symm
        _ = colour 64 := huntMarked_split_west colour
        _ = x := hx
    exact ⟨pair.1, h.1, hfirst,
      (huntMarked_split_north colour).trans hy,
      (huntMarked_split_east colour).trans hxp,
      (huntMarked_split_south colour).trans hyp⟩
  invFun c := by
    obtain ⟨old, hproper, hx, hy, hxp, hyp⟩ := c
    let colour := (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm
        (old, huntMarkedEdgeColour x y)
    have hsplit : huntMarkedCellSplitColour colour =
        (old, huntMarkedEdgeColour x y) := by
      exact (disjointSumColourEquiv huntWeakCrossoverCode
        huntMarkedEdgeCode (Fin 3)).apply_symm_apply _
    have hmarked : ProperThreeColouring huntMarkedCellCode colour := by
      apply (huntMarkedCell_colour_iff colour).mpr
      change ProperThreeColouring huntWeakCrossoverCode
          (huntMarkedCellSplitColour colour).1 ∧
        (huntMarkedCellSplitColour colour).1 0 ≠
          (huntMarkedCellSplitColour colour).1 10 ∧
        (huntMarkedCellSplitColour colour).2 0 =
          (huntMarkedCellSplitColour colour).1 0 ∧
        (huntMarkedCellSplitColour colour).2 1 =
          (huntMarkedCellSplitColour colour).1 10
      rw [hsplit]
      exact ⟨hproper, by simpa [hx, hy] using hxy,
        hx.symm, hy.symm⟩
    refine ⟨colour, hmarked, ?_, ?_, ?_, ?_⟩
    · have he : (huntMarkedCellSplitColour colour).2 0 = x := by
        rw [hsplit]
        rfl
      exact (huntMarked_split_west colour).symm.trans he
    · simpa only [← huntMarked_split_north colour, hsplit] using hy
    · simpa only [← huntMarked_split_east colour, hsplit] using hxp
    · simpa only [← huntMarked_split_south colour, hsplit] using hyp
  left_inv := by
    rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    change (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm
        ((huntMarkedCellSplitColour colour).1,
          huntMarkedEdgeColour x y) = colour
    have h := (huntMarkedCell_colour_iff colour).mp hproper
    have hwest : (huntMarkedCellSplitColour colour).2 0 = x :=
      (huntMarked_split_west colour).trans hx
    have hnorth : (huntMarkedCellSplitColour colour).2 1 = y := by
      calc
        (huntMarkedCellSplitColour colour).2 1 =
          (huntMarkedCellSplitColour colour).1 10 := h.2.2.2
        _ = colour 10 := huntMarked_split_north colour
        _ = y := hy
    have hedge : huntMarkedEdgeColour x y =
        (huntMarkedCellSplitColour colour).2 := by
      funext dart
      fin_cases dart
      · exact hwest.symm
      · exact hnorth.symm
    rw [hedge]
    exact (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm_apply_apply colour
  right_inv := by
    rintro ⟨old, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    exact congrArg Prod.fst
      ((disjointSumColourEquiv huntWeakCrossoverCode
        huntMarkedEdgeCode (Fin 3)).apply_symm_apply
          (old, huntMarkedEdgeColour x y))

/-- The marked cell retains Hunt's factor two exactly when the two
signals propagate and the marked input edge is properly coloured. -/
theorem huntMarkedPhysicalBoundaryFibre_card
    (x y xp yp : Fin 3) :
    Fintype.card (HuntMarkedPhysicalBoundaryFibre x y xp yp) =
      if xp = x ∧ yp = y ∧ x ≠ y then 2 else 0 := by
  classical
  by_cases hxy : x ≠ y
  · rw [Fintype.card_congr
      (huntMarkedPhysicalBoundaryFibreEquiv x y xp yp hxy),
      huntWeakPhysicalBoundaryFibre_card]
    by_cases hports : xp = x ∧ yp = y
    · simp [hports, hxy]
    · have htriple : ¬(xp = x ∧ yp = y ∧ x ≠ y) := by
        intro h
        exact hports ⟨h.1, h.2.1⟩
      simp [hports, htriple]
  · have hempty : IsEmpty (HuntMarkedPhysicalBoundaryFibre
        x y xp yp) := ⟨by
      rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
      have h := (huntMarkedCell_colour_iff colour).mp hproper
      have hfirst : (huntMarkedCellSplitColour colour).1 0 = x := by
        calc
          _ = (huntMarkedCellSplitColour colour).2 0 := h.2.2.1.symm
          _ = colour 64 := huntMarked_split_west colour
          _ = x := hx
      have hsecond : (huntMarkedCellSplitColour colour).1 10 = y :=
        (huntMarked_split_north colour).trans hy
      exact hxy (by simpa [hfirst, hsecond] using h.2.1)⟩
    rw [Fintype.card_eq_zero_iff.mpr hempty]
    simp [hxy]

end Undec.Core.Holant.Problem
