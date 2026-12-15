module

public import Undec.Core.Holant.Problem.CountingSymbolicWordBitPostfixProgram
public import Undec.Core.Holant.Problem.CountingTM2InitialRowFormula
public import Undec.Core.Holant.Problem.CountingTM2CanonicalBitIndex

/-!
# Source-and-slot printer for one canonical initial cell bit

The initial input stack reads the indexed symbolic paired word. Other
stacks start blank, so their cell-bit tests are fixed constants. A
single physical program for each fixed cell category receives the
public source and a binary slot index, and prints exactly the
existing typed `initialBitFormula` for that category and slot.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialCellPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2InitialRowFormula
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Fixed blank-stack comparison for a non-input stack. -/
def blankToken
    {tm : Turing.FinTM2} (k : tm.K)
    (symbol : Option (ReachableStackSymbol tm k)) :
    List (ℕ × ℕ) :=
  boolToken (decide (none = symbol))

/-- One physical cell-category client. The input stack delegates to
the checked indexed symbolic-word writer; other stacks emit one
construction-time constant token. -/
noncomputable def program
    (problem : CountingProblem)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  rcases cell with ⟨k, symbol⟩
  by_cases hk : k = problem.verifierMachine.tm.k₀
  · subst k
    exact SymbolicWordBitPostfixProgram.verifierProgram
      problem (symbol.map Subtype.val)
  · exact constant I L (blankToken k symbol)

/-- Exact typed initial-bit stream for any valid source-paid slot.
The cell kind is fixed by the verifier palette; the slot comes from
the public unary width. -/
theorem program_initialBitFormula
    (problem : CountingProblem)
    (cell : CellKind problem.verifierMachine.tm)
    (source : List Bool)
    (slot : Fin
      (problem.verifierStackPolynomial.eval source.length)) :
    (program problem cell).run (source, slot.val) =
      (initialBitFormula problem.verifierMachine.tm
        problem.verifierMachine.inputAlphabet.invFun
        source
        (problem.witnessLength.eval source.length)
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  rcases cell with ⟨k, symbol⟩
  by_cases hk : k = problem.verifierMachine.tm.k₀
  · subst k
    simpa [program, initialBitFormula] using
      (SymbolicWordBitPostfixProgram.verifierProgram_wordBit
        problem (symbol.map Subtype.val)
        source slot.val)
  · simp [program, initialBitFormula, hk]
    cases h : decide (none = symbol) <;>
      simp [blankToken, boolToken, h]
    all_goals rfl

end Undec.Core.Holant.Problem.VerifierCanonicalInitialCellPostfix
