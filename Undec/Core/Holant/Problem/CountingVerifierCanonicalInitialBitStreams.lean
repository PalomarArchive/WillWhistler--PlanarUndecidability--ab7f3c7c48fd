module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialCellRows

/-!
# Physical streams for every canonical initial-row bit

The fixed label and state sectors precede the source-paid stack-cell
sector. Their explicit ordered bit list is used as the syntax of a new
canonical initial relation; it avoids asking a finite machine to
compute any width-specific choice of enumeration.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.VerifierCanonicalInitialCellRows
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- Explicit fixed-sector then slot-major cell order for all public
one-hot bits of a verifier row. -/
def bitList
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) : List (BitIndex tm width) :=
  ((List.ofFn palette.label.symm).map Sum.inl) ++
    ((List.ofFn palette.state.symm).map
      (fun state => Sum.inr (Sum.inl state))) ++
    (List.ofFn (fun slot : Fin width =>
      (cellKinds tm palette).map
        (fun cell => Sum.inr (Sum.inr
          ⟨cell.1, slot, cell.2⟩)))).flatten

/-- The complete explicit list has the canonical one-row input
dimension. -/
theorem bitList_length
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) :
    (bitList tm palette width).length =
      palette.dimension width := by
  unfold bitList Palette.dimension
  unfold TM2FiniteBitCoding.BitIndex at *
  rw [List.length_append, List.length_append]
  simp only [List.length_ofFn,
    List.length_flatten, List.map_ofFn,
    List.sum_ofFn]
  simp
  omega

/-- Constant stream for one initial program-label bit. -/
noncomputable def labelToken
    (tm : Turing.FinTM2) (label : Option tm.Λ) :
    List (ℕ × ℕ) :=
  boolToken (decide (some tm.main = label))

/-- Constant stream for one initial internal-state bit. -/
noncomputable def stateToken
    (tm : Turing.FinTM2) (state : tm.σ) :
    List (ℕ × ℕ) :=
  boolToken (decide (tm.initialState = state))

/-- Physically print the fixed label/state prefix. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R := by
  let tm := problem.verifierMachine.tm
  let labels : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.label.symm).map
        (fun label => constant B L (labelToken tm label)))
  let states : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.state.symm).map
        (fun state => constant B L (stateToken tm state)))
  exact (appendFramedList L).comp
    (labels.fanout states)

@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (labelToken problem.verifierMachine.tm) ++
      (List.ofFn palette.state.symm).map
        (stateToken problem.verifierMachine.tm) := by
  simp [headProgram, Function.comp_def]

/-- Actual source-to-stream program for every initial row bit. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (appendFramedList L).comp
    ((headProgram problem palette).fanout
      (VerifierCanonicalInitialCellRows.program
        problem palette))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (VerifierCanonicalInitialCellRows.program
          problem palette).run source := rfl

theorem labelToken_initialBit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (label : Option tm.Λ) :
    labelToken tm label =
      (TM2InitialRowFormula.initialBitFormula
        tm alphabet source witnessLength width
        (.inl label)).postfixTokens := by
  change boolToken (decide (some tm.main = label)) =
    (Undec.Core.Holant.Problem.TM2InitialRowFormula.initialBitFormula
      tm alphabet source witnessLength width
      (.inl label)).postfixTokens
  cases h : decide (some tm.main = label) <;>
    simp [boolToken,
      TM2InitialRowFormula.initialBitFormula, h]
  all_goals rfl

theorem stateToken_initialBit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (state : tm.σ) :
    stateToken tm state =
      (TM2InitialRowFormula.initialBitFormula
        tm alphabet source witnessLength width
        (.inr (.inl state))).postfixTokens := by
  cases h : decide (tm.initialState = state) <;>
    simp [stateToken, boolToken,
      TM2InitialRowFormula.initialBitFormula, h]
  all_goals rfl

/-- The physical source printer matches the typed initial-bit
formula streams in the explicit canonical order. -/
theorem program_initialBitFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          (TM2InitialRowFormula.initialBitFormula
            problem.verifierMachine.tm
            problem.verifierMachine.inputAlphabet.invFun
            source
            (problem.witnessLength.eval source.length)
            (problem.verifierStackPolynomial.eval source.length)
            bit).postfixTokens) := by
  rw [program_run, headProgram_run,
    VerifierCanonicalInitialCellRows.program_initialCellFormulas]
  unfold bitList
  unfold TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp_rw [labelToken_initialBit
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    source
    (problem.witnessLength.eval source.length)
    (problem.verifierStackPolynomial.eval source.length),
    stateToken_initialBit
      problem.verifierMachine.tm
      problem.verifierMachine.inputAlphabet.invFun
      source
      (problem.witnessLength.eval source.length)
      (problem.verifierStackPolynomial.eval source.length)]

end Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
