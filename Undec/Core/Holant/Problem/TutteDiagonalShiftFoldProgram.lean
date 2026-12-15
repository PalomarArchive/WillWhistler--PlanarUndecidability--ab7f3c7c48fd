module

public import Undec.Core.Holant.Problem.TutteDiagonalShiftStepCorrect
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Physical Horner fold for shifting a polynomial by one

The input coefficients are descending. The checked local client
updates an ascending vector by `A(s) ↦ c + (1+s)A(s)`. A capped
standard-TM2 list fold iterates that client over the actual input
frames. The prefix-size proof and polynomial substitution identity
are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "U" => unaryNatBitEncoding
local notation "CappedEncoding" => prodBitEncoding U IL

/-- Costed local client in the state-first order required by the
framed-list fold. -/
noncomputable def diagonalShiftFoldStepProgram :
    Program (List ℤ × ℤ) (List ℤ)
      (prodBitEncoding IL I) IL :=
  diagonalShiftStepProgram.comp (swapProduct IL I)

@[simp] theorem diagonalShiftFoldStepProgram_run
    (ascending : List ℤ) (coefficient : ℤ) :
    diagonalShiftFoldStepProgram.run (ascending, coefficient) =
      diagonalShiftStep coefficient ascending := by
  simp [diagonalShiftFoldStepProgram]

/-- Source-paid standard-TM2 Horner fold. It is total on every signed
coefficient list; the guard resets if an intermediate vector exceeds
the printed cubic input-size cap. -/
noncomputable def diagonalShiftFoldProgram :
    Program (List ℤ) (List ℤ) IL IL := by
  let cap : Program _ ℕ IL U := physicalMonomialBudget IL 100 3
  let initial : Program _ (List ℤ) IL IL := constant IL IL []
  let prepared : Program _
      ((ℕ × List ℤ) × List ℤ)
      IL (prodBitEncoding CappedEncoding IL) :=
    (cap.fanout initial).fanout (Program.identity IL)
  let folded : Program _ (ℕ × List ℤ) IL CappedEncoding :=
    (cappedThreadFold IL I diagonalShiftFoldStepProgram []).comp
      prepared
  exact (projectSecond U IL).comp folded

/-- A bound for each ordinary prefix state makes the physical guard
inactive, yielding the exact unguarded Horner fold. -/
theorem diagonalShiftFoldProgram_run_of_prefixBound
    (descending : List ℤ)
    (hprefix : ∀ consumed remaining : List ℤ,
      descending = consumed ++ remaining →
      (IL).size
        (stateAfter diagonalShiftFoldStepProgram.run [] consumed) ≤
        100 * ((IL).size descending + 1) ^ 3) :
    diagonalShiftFoldProgram.run descending =
      stateAfter diagonalShiftFoldStepProgram.run [] descending := by
  change
    ((cappedThreadFold IL I diagonalShiftFoldStepProgram []).run
      (((physicalMonomialBudget IL 100 3).run descending, []),
        descending)).2 = _
  rw [physicalMonomialBudget_run]
  rw [cappedThreadFold_run_of_prefixBound
    IL I diagonalShiftFoldStepProgram [] [] _ descending hprefix]
  rfl

end Undec.Core.Holant.Problem
