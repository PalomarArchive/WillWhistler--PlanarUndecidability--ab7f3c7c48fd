module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntMarkedCell
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin
public import Mathlib.Tactic

/-!
# Colour law for the marked Hunt cell

The extra edge has a unique colouring once the west and north colours
are fixed; it accepts exactly when they differ. Thus the marked box
has the same local multiplicity as Hunt's unmarked crossover on the
allowed boundary assignments.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem huntMarkedEdgeCode_colour_iff
    (colour : Fin 2 → Fin 3) :
    ProperThreeColouring huntMarkedEdgeCode colour ↔
      colour 0 ≠ colour 1 := by
  constructor
  · intro h
    have h01 : colour (1 : Fin 2) ≠ colour 0 := by
      simpa only [show huntMarkedEdgeCode.pairing
        (0 : Fin 2) = (1 : Fin 2) from rfl] using
          h.2 (0 : Fin 2)
    exact h01.symm
  · intro h
    constructor
    · intro dart
      fin_cases dart <;> rfl
    · intro dart
      fin_cases dart
      · exact h.symm
      · exact h

def huntMarkedCellSplitColour
    (colour : Fin 66 → Fin 3) :
    (Fin 64 → Fin 3) × (Fin 2 → Fin 3) :=
  disjointSumColourEquiv huntWeakCrossoverCode
    huntMarkedEdgeCode (Fin 3) colour

theorem huntMarkedCell_colour_iff
    (colour : Fin 66 → Fin 3) :
    ProperThreeColouring huntMarkedCellCode colour ↔
      let pair := huntMarkedCellSplitColour colour
      ProperThreeColouring huntWeakCrossoverCode pair.1 ∧
        pair.1 0 ≠ pair.1 10 ∧
        pair.2 0 = pair.1 0 ∧
        pair.2 1 = pair.1 10 := by
  let pair := huntMarkedCellSplitColour colour
  have hsecond := properThreeColouring_joinVertexCorners_iff
    huntMarkedFirstCode huntMarkedFirstInput.property.1
    (6 : Fin 66) (65 : Fin 66)
    huntMarkedFirst_y_edge_notSameVertex colour
  have hfirst := properThreeColouring_disjointSum_join_iff
    huntWeakCrossoverCode huntMarkedEdgeCode
    huntWeakCrossoverCode_isPlane.1 huntMarkedEdgeCode_isPlane.1
    (4 : Fin 64) (0 : Fin 2) colour
  change ProperThreeColouring huntMarkedFirstCode colour ↔
    ProperThreeColouring huntWeakCrossoverCode pair.1 ∧
    ProperThreeColouring huntMarkedEdgeCode pair.2 ∧
      pair.1 4 = pair.2 0 at hfirst
  change ProperThreeColouring huntMarkedCellCode colour ↔
    ProperThreeColouring huntMarkedFirstCode colour ∧
      pair.1 6 = pair.2 1 at hsecond
  constructor
  · intro h
    obtain ⟨hfirstProper, hsecondEq⟩ := hsecond.mp h
    obtain ⟨hcross, hedge, hfirstEq⟩ := hfirst.mp hfirstProper
    have hx : pair.1 0 = pair.1 4 := hcross.1 (4 : Fin 64)
    have hy : pair.1 10 = pair.1 6 := hcross.1 (6 : Fin 64)
    have hneq : pair.2 0 ≠ pair.2 1 :=
      (huntMarkedEdgeCode_colour_iff pair.2).mp hedge
    refine ⟨hcross, ?_, ?_, ?_⟩
    · intro heq
      exact hneq ((hfirstEq.symm.trans hx.symm).trans
        (heq.trans (hy.trans hsecondEq)))
    · exact hfirstEq.symm.trans hx.symm
    · exact hsecondEq.symm.trans hy.symm
  · rintro ⟨hcross, hneq, hedge0, hedge1⟩
    have hx : pair.1 0 = pair.1 4 := hcross.1 (4 : Fin 64)
    have hy : pair.1 10 = pair.1 6 := hcross.1 (6 : Fin 64)
    apply hsecond.mpr
    constructor
    · apply hfirst.mpr
      refine ⟨hcross, (huntMarkedEdgeCode_colour_iff pair.2).mpr ?_, ?_⟩
      · intro heq
        apply hneq
        calc
          pair.1 0 = pair.2 0 := hedge0.symm
          _ = pair.2 1 := heq
          _ = pair.1 10 := hedge1
      · exact hx.symm.trans hedge0.symm
    · exact hy.symm.trans hedge1.symm

end Undec.Core.Holant.Problem
