module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenFibre
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeBoundary

/-!
# Exact framed count for all physical open clause colourings

We fix the two anchor colours, the three guarded signal colours, and
the three independent boundary colours in one supplied colour frame.
Every proper colouring of the actual 40-flag open cell is then counted,
with no restriction to an a priori chosen parametric colouring table.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped BigOperators

/-- The boundary endpoint of each pendant edge carries the opposite
Boolean colour from its framed signal endpoint. -/
theorem framedOpenClause_pendant_ne
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool)
    (vertexColour : Fin 11 → Fin 3)
    (hports : oneInThreeClauseFivePortsMatch
      frame bits vertexColour) :
    vertexColour 3 ≠ frame (sourceVariableColour (bits 0)) ∧
      vertexColour 4 ≠ frame (sourceVariableColour (bits 1)) ∧
      vertexColour 5 ≠ frame (sourceVariableColour (bits 2)) := by
  rcases hports with ⟨_, _, hfirst, hsecond, hthird⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst]
    apply frame.injective.ne
    cases bits 0 <;> decide
  · rw [hsecond]
    apply frame.injective.ne
    cases bits 1 <;> decide
  · rw [hthird]
    apply frame.injective.ne
    cases bits 2 <;> decide

/-- All physical open flag-colourings with the prescribed five-port
frame and three boundary colours, including every possible private
colour assignment. -/
def OneInThreeOpenFramedColouring
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) :=
  {colour : Fin 40 → Fin 3 //
    OpenShapeProperThreeColouring oneInThreeClauseOpenShape colour ∧
      oneInThreeClauseFivePortsMatch frame bits
        (oneInThreeClauseOpenExtract colour).1 ∧
      (oneInThreeClauseOpenExtract colour).2 =
        fun port => frame (sourceVariableColour (bits port))}

/-- Forget the three fixed boundary colours. The remaining physical
open-cell colourings are exactly the old eleven-vertex fibre. -/
noncomputable def oneInThreeOpenFramedColouringEquiv
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) :
    OneInThreeOpenFramedColouring frame bits ≃
      {vertexColour : Fin 11 → Fin 3 //
        oneInThreeClauseFivePortsMatch frame bits vertexColour ∧
          oneInThreeClauseEdgesProper vertexColour} where
  toFun colour := by
    let vertexColour := (oneInThreeClauseOpenExtract colour.1).1
    refine ⟨vertexColour, colour.2.2.1, ?_⟩
    have hfull :=
      (oneInThreeClauseOpenColouringEquiv
        ⟨colour.1, colour.2.1⟩).property
    exact hfull.1
  invFun vertexColour := by
    let boundaryColour : Fin 3 → Fin 3 :=
      fun port => frame (sourceVariableColour (bits port))
    let full := oneInThreeClauseOpenFlagColour
      vertexColour.1 boundaryColour
    have hpendant := framedOpenClause_pendant_ne
      frame bits vertexColour.1 vertexColour.2.1
    have hproper : OpenShapeProperThreeColouring
        oneInThreeClauseOpenShape full := by
      apply (oneInThreeClauseOpenFlagColour_iff
        vertexColour.1 boundaryColour).mpr
      exact ⟨vertexColour.2.2,
        hpendant.1, hpendant.2.1, hpendant.2.2⟩
    refine ⟨full, hproper, ?_, ?_⟩
    · simpa [full, boundaryColour,
        oneInThreeClauseOpenExtract_flagColour] using
        vertexColour.2.1
    · simp [full, boundaryColour,
        oneInThreeClauseOpenExtract_flagColour]
  left_inv colour := by
    apply Subtype.ext
    change oneInThreeClauseOpenFlagColour
      (oneInThreeClauseOpenExtract colour.1).1
      (fun port => frame (sourceVariableColour (bits port))) = colour.1
    calc
      oneInThreeClauseOpenFlagColour
          (oneInThreeClauseOpenExtract colour.1).1
          (fun port => frame (sourceVariableColour (bits port))) =
        oneInThreeClauseOpenFlagColour
          (oneInThreeClauseOpenExtract colour.1).1
          (oneInThreeClauseOpenExtract colour.1).2 := by
            exact congrArg
              (oneInThreeClauseOpenFlagColour
                (oneInThreeClauseOpenExtract colour.1).1)
              colour.2.2.2.symm
      _ = colour.1 :=
        oneInThreeClauseOpenFlagColour_extract
          colour.1 colour.2.1
  right_inv vertexColour := by
    apply Subtype.ext
    exact congrArg Prod.fst
      (oneInThreeClauseOpenExtract_flagColour
        vertexColour.1
        (fun port => frame (sourceVariableColour (bits port))))

/-- The complete physical open-cell fibre has factor one for a
satisfying clause and zero otherwise, in every supplied colour frame. -/
theorem oneInThreeOpenFramedColouring_card
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) :
    Nat.card (OneInThreeOpenFramedColouring frame bits) =
      if OneInThree (bits 0) (bits 1) (bits 2)
      then 1 else 0 := by
  classical
  rw [Nat.card_congr
    (oneInThreeOpenFramedColouringEquiv frame bits)]
  simpa only [Nat.card_eq_fintype_card] using
    oneInThreeClause_fivePort_count frame bits

/-- The physical host encounters the open cell's three signals in
reverse cyclic order. One-in-three satisfaction, and therefore the
factor-one local count, is invariant under that reversal. -/
theorem oneInThreeOpenFramedColouring_card_reversed
    (frame : Equiv.Perm (Fin 3))
    (hostBits : Fin 3 → Bool) :
    Nat.card
      (OneInThreeOpenFramedColouring frame
        (fun port => hostBits port.rev)) =
      if OneInThree (hostBits 0) (hostBits 1) (hostBits 2)
      then 1 else 0 := by
  rw [oneInThreeOpenFramedColouring_card]
  have hreverse :
      OneInThree (hostBits (0 : Fin 3).rev)
          (hostBits (1 : Fin 3).rev)
          (hostBits (2 : Fin 3).rev) ↔
        OneInThree (hostBits 0) (hostBits 1) (hostBits 2) := by
    simp [OneInThree, Nat.add_comm, Nat.add_assoc]
  change (if OneInThree (hostBits 2) (hostBits 1) (hostBits 0)
      then 1 else 0) =
    if OneInThree (hostBits 0) (hostBits 1) (hostBits 2)
      then 1 else 0
  have hpred : OneInThree (hostBits 2) (hostBits 1) (hostBits 0) ↔
      OneInThree (hostBits 0) (hostBits 1) (hostBits 2) := by
    simpa using hreverse
  by_cases h : OneInThree (hostBits 0) (hostBits 1) (hostBits 2)
  · have hr := hpred.mpr h
    simp [h, hr]
  · have hr : ¬ OneInThree (hostBits 2) (hostBits 1) (hostBits 0) :=
      fun hv => h (hpred.mp hv)
    simp [h, hr]

/-- Summing the independent local fibre over all six possible global
three-colour frames gives the exact six-factor count for one clause.
This is local accounting; a global reduction must synchronize the same
frame between every clause disc. -/
theorem oneInThreeOpenFramedColouring_sum_frames
    (hostBits : Fin 3 → Bool) :
    (∑ frame : Equiv.Perm (Fin 3),
      Nat.card (OneInThreeOpenFramedColouring frame
        (fun port => hostBits port.rev))) =
      6 * (if OneInThree (hostBits 0) (hostBits 1) (hostBits 2)
        then 1 else 0) := by
  classical
  simp_rw [oneInThreeOpenFramedColouring_card_reversed]
  have hframes : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    decide
  simp [hframes]

end Undec.Core.Holant.Problem
