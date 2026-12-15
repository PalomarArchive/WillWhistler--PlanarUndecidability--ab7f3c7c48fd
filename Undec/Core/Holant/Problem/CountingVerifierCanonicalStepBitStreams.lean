module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalStepFieldPostfix
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialBitStreams
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Physical streams for the complete canonical predicted next row

Fixed label and state streams precede a source-paid slot-major list
of cell streams. The physical order is the same explicit bit order
used by the initial and final printers. Every stream is exactly the
typed canonical total-step bit formula.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalStepBitStreams

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
open Undec.Core.Holant.Problem.VerifierCanonicalStepFieldPostfix

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "S" => listBitEncoding R
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- At one source-paid stack slot, run each fixed cell-category next
bit printer. -/
noncomputable def slotProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool × ℕ)
      (List (List (ℕ × ℕ))) I R :=
  listFixedPrograms I L
    ((cellKinds problem.verifierMachine.tm palette).map
      (VerifierCanonicalStepFieldPostfix.cellProgram
        problem palette))

@[simp] theorem slotProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (slot : ℕ) :
    (slotProgram problem palette).run (source, slot) =
      (cellKinds problem.verifierMachine.tm palette).map
        (fun cell =>
          (VerifierCanonicalStepFieldPostfix.cellProgram
            problem palette cell).run (source, slot)) := by
  simp [slotProgram, List.map_map,
    Function.comp_def]

/-- Source-paid row-major physical cell streams. -/
noncomputable def cellProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R := by
  let width : Program _ _ B U :=
    VerifierDimensionsProgram.sourcePolynomial
      problem.verifierStackPolynomial
  let slots : Program _ _ B (listBitEncoding N) :=
    unaryRange.comp width
  let source : Program _ _ B B := Program.identity B
  let nested : Program _ _ B S :=
    (retainedWordRow (slotProgram problem palette)).comp
      (source.fanout slots)
  exact (flattenFramedList L).comp nested

@[simp] theorem cellProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (cellProgram problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                (VerifierCanonicalStepFieldPostfix.cellProgram
                  problem palette cell).run
                    (source, slot)))).flatten := by
  simp [cellProgram, slotProgram_run]

/-- Physical source context with a fixed dummy slot for a label or
state bit printer. -/
noncomputable def sourceZero :
    Program (List Bool) (List Bool × ℕ) B I :=
  (Program.identity B).fanout (constant B N 0)

noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R := by
  let labels : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.label.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.labelProgram
            problem palette value).comp sourceZero))
  let states : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.state.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.stateProgram
            problem palette value).comp sourceZero))
  exact (appendFramedList L).comp
    (labels.fanout states)

@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.labelProgram
            problem palette value).run (source, 0)) ++
      (List.ofFn palette.state.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.stateProgram
            problem palette value).run (source, 0)) := by
  simp [headProgram, sourceZero,
    Function.comp_def]

/-- Physical complete predicted-next-bit stream list. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (appendFramedList L).comp
    ((headProgram problem palette).fanout
      (cellProgram problem palette))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (cellProgram problem palette).run source := rfl

/-- Every physically generated term is the exact canonical
total-step bit formula in explicit row order. -/
theorem program_stepBitFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          (VerifierCanonicalTransitionSemantics.stepBit
            problem.verifierMachine.tm palette
            (problem.verifierStackPolynomial.eval source.length)
            bit).postfixTokens) := by
  let width := problem.verifierStackPolynomial.eval source.length
  rw [program_run, headProgram_run, cellProgram_run]
  change _ =
    (bitList problem.verifierMachine.tm palette width).map
      (fun bit =>
        (VerifierCanonicalTransitionSemantics.stepBit
          problem.verifierMachine.tm palette width
          bit).postfixTokens)
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  unfold bitList
  unfold Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp_rw [VerifierCanonicalStepFieldPostfix.labelProgram_tokens,
    VerifierCanonicalStepFieldPostfix.stateProgram_tokens]
  congr 1
  congr 1
  congr 1
  funext slot
  apply List.map_congr_left
  intro cell _
  exact VerifierCanonicalStepFieldPostfix.cellProgram_tokens
    problem palette cell source slot

end Undec.Core.Holant.Problem.VerifierCanonicalStepBitStreams
