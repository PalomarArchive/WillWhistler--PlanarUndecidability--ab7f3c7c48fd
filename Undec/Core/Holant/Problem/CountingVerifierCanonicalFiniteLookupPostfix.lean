module

public import Undec.Core.Holant.Problem.CountingBooleanFiniteLookupPostfixProgram
public import Undec.Core.Holant.Problem.CountingTM2CanonicalBitIndex
public import Undec.Core.Holant.Problem.CountingVerifierTableauResources

/-!
# Source-uniform finite control tokens on canonical verifier wires

The finite control labels, states, and top stack symbols have fixed
canonical row coordinates. Their truth-table postfix streams can
therefore be written by physical programs from the public source word,
without consulting the width-dependent `Fintype.equivFin` used by the
older semantic circuit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalFiniteLookupPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding

/-- Every source-paid verifier stack width has at least the three
physical bits of the paired machine input. -/
theorem stackWidth_positive
    (problem : CountingProblem) (source : List Bool) :
    0 < problem.verifierStackPolynomial.eval source.length := by
  rw [CountingProblem.verifierStackPolynomial_eval,
    CountingProblem.verifierInputPolynomial_eval]
  omega

/-- A fixed internal-state one-hot coordinate of the canonical row. -/
noncomputable def stateWire
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (state : problem.verifierMachine.tm.σ) :
    Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) :=
  palette.wire _ (.inr (.inl state))

/-- Physical numeric printer for a state coordinate. Its result is
independent of the source length. -/
noncomputable def stateWireProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (state : problem.verifierMachine.tm.σ) :
    Program (List Bool) ℕ B N :=
  constant B N
    (palette.labelCount + (palette.state state).val)

@[simp] theorem stateWireProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (state : problem.verifierMachine.tm.σ)
    (source : List Bool) :
    (stateWireProgram problem palette state).run source =
      (stateWire problem palette source state).val := by
  simp [stateWireProgram, stateWire]

/-- Direct canonical state-function formula, with no old wire-order
permutation in the definition. -/
noncomputable def stateFormula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ → Output)
    (target : Output) (source : List Bool) :
    BooleanExpression (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact finiteLookup function target
    (stateWire problem palette source)

/-- Source-word physical printer for the exact canonical state lookup
postfix stream. -/
noncomputable def stateProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ → Output)
    (target : Output) :
    Program (List Bool) (List (ℕ × ℕ)) B L := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact BooleanExpression.FiniteLookupPostfixProgram.program
    B function target (stateWireProgram problem palette)

theorem stateProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ → Output)
    (target : Output) (source : List Bool) :
    (stateProgram problem palette function target).run source =
      (stateFormula problem palette function target source).postfixTokens := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact BooleanExpression.FiniteLookupPostfixProgram.program_finiteLookup
    B function target (stateWireProgram problem palette)
      (fun source => palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (stateWire problem palette)
      (by intro state source
          exact stateWireProgram_run problem palette state source)
      source

/-- A canonical top-of-stack one-hot wire for a fixed physical stack. -/
noncomputable def topWire
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (k : problem.verifierMachine.tm.K)
    (symbol : Option (ReachableStackSymbol
      problem.verifierMachine.tm k)) :
    Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) :=
  palette.wire _ (.inr (.inr
    ⟨k, ⟨0, stackWidth_positive problem source⟩, symbol⟩))

/-- Physical numeric printer for a fixed top-of-stack coordinate. -/
noncomputable def topWireProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (k : problem.verifierMachine.tm.K)
    (symbol : Option (ReachableStackSymbol
      problem.verifierMachine.tm k)) :
    Program (List Bool) ℕ B N :=
  constant B N
    (palette.labelCount + palette.stateCount +
      (palette.cell ⟨k, symbol⟩).val)

@[simp] theorem topWireProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (k : problem.verifierMachine.tm.K)
    (symbol : Option (ReachableStackSymbol
      problem.verifierMachine.tm k))
    (source : List Bool) :
    (topWireProgram problem palette k symbol).run source =
      (topWire problem palette source k symbol).val := by
  simp [topWireProgram, topWire]

/-- Direct canonical state/top truth-table formula. -/
noncomputable def stateTopFormula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (k : problem.verifierMachine.tm.K)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ ×
      Option (ReachableStackSymbol
        problem.verifierMachine.tm k) → Output)
    (target : Output) (source : List Bool) :
    BooleanExpression (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  letI : Fintype (ReachableStackSymbol
    problem.verifierMachine.tm k) :=
    reachableStackSymbolFintype problem.verifierMachine.tm k
  exact finiteLookupPair function target
    (stateWire problem palette source)
    (topWire problem palette source k)

/-- Source-word physical printer for the exact canonical state/top
lookup postfix stream. -/
noncomputable def stateTopProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (k : problem.verifierMachine.tm.K)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ ×
      Option (ReachableStackSymbol
        problem.verifierMachine.tm k) → Output)
    (target : Output) :
    Program (List Bool) (List (ℕ × ℕ)) B L := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  letI : Fintype (ReachableStackSymbol
    problem.verifierMachine.tm k) :=
    reachableStackSymbolFintype problem.verifierMachine.tm k
  exact BooleanExpression.FiniteLookupPostfixProgram.pairProgram
    B function target
      (stateWireProgram problem palette)
      (topWireProgram problem palette k)

theorem stateTopProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (k : problem.verifierMachine.tm.K)
    {Output : Type*} [DecidableEq Output]
    (function : problem.verifierMachine.tm.σ ×
      Option (ReachableStackSymbol
        problem.verifierMachine.tm k) → Output)
    (target : Output) (source : List Bool) :
    (stateTopProgram problem palette k
      function target).run source =
      (stateTopFormula problem palette k
        function target source).postfixTokens := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  letI : Fintype (ReachableStackSymbol
    problem.verifierMachine.tm k) :=
    reachableStackSymbolFintype problem.verifierMachine.tm k
  exact BooleanExpression.FiniteLookupPostfixProgram.pairProgram_finiteLookupPair
    B function target
      (stateWireProgram problem palette)
      (topWireProgram problem palette k)
      (fun source => palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (stateWire problem palette)
      (topWire problem palette · k)
      (by intro state source
          exact stateWireProgram_run problem palette state source)
      (by intro symbol source
          exact topWireProgram_run problem palette k symbol source)
      source

end Undec.Core.Holant.Problem.VerifierCanonicalFiniteLookupPostfix
