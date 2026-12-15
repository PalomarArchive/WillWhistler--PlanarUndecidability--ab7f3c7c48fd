module

public import Undec.Core.Holant.Problem.CountingSymbolicPairedWordStreams
public import Undec.Core.Holant.Problem.CountingVerifierDimensionsProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect

/-!
# Physical indexed equality test of the symbolic paired input word

The source and witness-cell tests are first printed as framed streams.
A standard-TM2 indexed selector reads the requested binary position;
outside the word it returns the exact constant for the missing cell.
The verifier-specific client obtains the unary witness length from the
public source polynomial before invoking this selector.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SymbolicWordBitPostfixProgram

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.SymbolicInputWord
open Undec.Core.Holant.Problem.SymbolicPairedWordStreams
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding
local notation "C" => prodBitEncoding B U
local notation "I" => prodBitEncoding C N
local notation "J" => prodBitEncoding B N

/-- Exact default postfix constant for a missing word cell. -/
def missingToken
    {α : Type} (target : Option α) : List (ℕ × ℕ) :=
  if target.isNone then [(1, 0)] else [(0, 0)]

theorem missingToken_optional
    {α : Type} [DecidableEq α]
    (target : Option α) {inputs : ℕ} :
    missingToken target =
      (optionalEqualFormula
        (none : Option (Cell α inputs)) target).postfixTokens := by
  cases target <;> rfl

/-- Input packet: source word, unary witness length, binary cell
index. The selected stream is a literal physical TM2 output. -/
noncomputable def program
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α) :
    Program ((List Bool × ℕ) × ℕ)
      (List (ℕ × ℕ)) I L := by
  let context : Program _ _ I C := projectFirst C N
  let index : Program _ _ I N := projectSecond C N
  let streams : Program _ _ I R :=
    (SymbolicPairedWordStreams.program alphabet target).comp
      context
  exact (selectFramedListGetD L
    (missingToken target)).comp
      (index.fanout streams)

@[simp] theorem program_run
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α)
    (source : List Bool) (witnessLength index : ℕ) :
    (program alphabet target).run
        ((source, witnessLength), index) =
      ((SymbolicPairedWordStreams.program alphabet target).run
        (source, witnessLength))[index]?.getD
          (missingToken target) := by
  simp [program]

/-- Exact typed `wordBit` postfix stream, including the blank case. -/
theorem program_wordBit
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α)
    (source : List Bool) (witnessLength index : ℕ) :
    (program alphabet target).run
        ((source, witnessLength), index) =
      (wordBit
        ((pairedCells source witnessLength).map
          (Cell.map alphabet))
        index target).postfixTokens := by
  rw [program_run,
    SymbolicPairedWordStreams.program_pairedCells]
  simp only [wordBit, List.getElem?_map]
  cases hcell : (pairedCells source witnessLength)[index]? with
  | none =>
      simpa [hcell] using
        (missingToken_optional target
          (inputs := witnessLength))
  | some cell =>
      simp

/-- A verifier-specific source-and-index program. The witness count
is evaluated in unary from the public source's physical length. -/
noncomputable def verifierProgram
    (problem : CountingProblem)
    (target : Option
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀)) :
    Program (List Bool × ℕ)
      (List (ℕ × ℕ)) J L := by
  let source : Program _ _ J B := projectFirst B N
  let index : Program _ _ J N := projectSecond B N
  let witnessLength : Program _ _ J U :=
    (VerifierDimensionsProgram.sourcePolynomial
      problem.witnessLength).comp source
  let context : Program _ _ J C :=
    source.fanout witnessLength
  letI : DecidableEq
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀) := Classical.decEq _
  exact (program
    problem.verifierMachine.inputAlphabet.invFun
      target).comp (context.fanout index)

theorem verifierProgram_wordBit
    (problem : CountingProblem)
    (target : Option
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀))
    (source : List Bool) (index : ℕ) :
    (verifierProgram problem target).run
        (source, index) =
      (wordBit
        (machineInputCells problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun
          source
          (problem.witnessLength.eval source.length))
        index target).postfixTokens := by
  letI : DecidableEq
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀) := Classical.decEq _
  simpa [verifierProgram,
    machineInputCells] using
    (program_wordBit
      problem.verifierMachine.inputAlphabet.invFun
      target source
      (problem.witnessLength.eval source.length) index)

end Undec.Core.Holant.Problem.SymbolicWordBitPostfixProgram
