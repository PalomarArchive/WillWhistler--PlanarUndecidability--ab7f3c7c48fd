module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialCellPostfix
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalCellRows
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Physical canonical initial cell streams across the whole stack width

The public source is retained while the input-paid unary stack width
generates each binary slot. At one slot, a fixed palette-sized family
of actual cell programs prints the initial-bit streams. The resulting
nested list is physically flattened into canonical row-major order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialCellRows

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.VerifierCanonicalInitialCellPostfix

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "S" => listBitEncoding R
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- For one source and binary slot, run every fixed cell-kind initial
formula printer in canonical category order. -/
noncomputable def slotProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool × ℕ)
      (List (List (ℕ × ℕ))) I R :=
  listFixedPrograms I L
    ((cellKinds problem.verifierMachine.tm palette).map
      (VerifierCanonicalInitialCellPostfix.program problem))

@[simp] theorem slotProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (slot : ℕ) :
    (slotProgram problem palette).run (source, slot) =
      (cellKinds problem.verifierMachine.tm palette).map
        (fun cell =>
          (VerifierCanonicalInitialCellPostfix.program
            problem cell).run (source, slot)) := by
  simp [slotProgram, List.map_map,
    Function.comp_def]

/-- Source-paid physical printer for every canonical cell-coordinate
initial formula stream. -/
noncomputable def program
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

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                (VerifierCanonicalInitialCellPostfix.program
                  problem cell).run (source, slot)))).flatten := by
  simp [program, slotProgram_run]

/-- Every physically printed cell stream is the exact typed
initial-bit formula at its canonical row-major coordinate. -/
theorem program_initialCellFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (List.ofFn (fun slot : Fin
        (problem.verifierStackPolynomial.eval source.length) =>
          (cellKinds problem.verifierMachine.tm palette).map
            (fun cell =>
              (TM2InitialRowFormula.initialBitFormula
                problem.verifierMachine.tm
                problem.verifierMachine.inputAlphabet.invFun
                source
                (problem.witnessLength.eval source.length)
                (problem.verifierStackPolynomial.eval source.length)
                (.inr (.inr
                  ⟨cell.1, slot, cell.2⟩))).postfixTokens))).flatten := by
  rw [program_run]
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  congr 1
  congr 1
  funext slot
  apply List.map_congr_left
  intro cell _
  exact program_initialBitFormula problem cell source slot

end Undec.Core.Holant.Problem.VerifierCanonicalInitialCellRows
