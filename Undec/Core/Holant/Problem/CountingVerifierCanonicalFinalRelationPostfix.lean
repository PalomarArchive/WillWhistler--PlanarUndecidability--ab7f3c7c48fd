module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalTargetBitStreams
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalFiniteLookupPostfix
public import Undec.Core.Holant.Problem.CountingBooleanPostfixConjunction

/-!
# Direct physical postfix printer for the canonical accepting final row

The accepting halt configuration has a one-symbol output stack, so
every source-paid stack width contains it. Whether its alphabet is
supported by the verifier's finite one-hot code is fixed with the
verifier. An unsupported target yields the literal false stream; a
supported target uses the checked physical target-literal rows and
the physical big-conjunction assembler.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalFinalRelationPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2CanonicalTargetLiteral
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding

/-- Every stack of the fixed accepting halt configuration fits the
source-paid verifier width. -/
theorem haltWidth
    (problem : CountingProblem)
    (source : List Bool)
    (k : problem.verifierMachine.tm.K) :
    ((problem.verifierBooleanHalt true).stk k).length ≤
      problem.verifierStackPolynomial.eval source.length := by
  have hpositive :=
    VerifierCanonicalFiniteLookupPostfix.stackWidth_positive
      problem source
  by_cases hk : k = problem.verifierMachine.tm.k₁
  · subst k
    simp [CountingProblem.verifierBooleanHalt,
      Turing.haltList, encodeBool]
    omega
  · simp [CountingProblem.verifierBooleanHalt,
      Turing.haltList, hk]

/-- The old target-formula width guard reduces to its fixed support
condition for the accepting halt configuration. -/
theorem haltGuard_iff_support
    (problem : CountingProblem)
    (source : List Bool) :
    (Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true) ∧
      ∀ k : problem.verifierMachine.tm.K,
        ((problem.verifierBooleanHalt true).stk k).length ≤
          problem.verifierStackPolynomial.eval source.length) ↔
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true) := by
  constructor
  · exact And.left
  · intro hsupport
    exact ⟨hsupport, haltWidth problem source⟩

/-- Direct canonical formula for the fixed accepting final row. -/
noncomputable def formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length)) :=
  if hsupport :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true) then
    BooleanExpression.bigAnd
      ((bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
          (literal problem.verifierMachine.tm palette
            (problem.verifierStackPolynomial.eval source.length)
            ⟨problem.verifierBooleanHalt true,
              hsupport, haltWidth problem source⟩))
  else .falseExpr

/-- Actual source-to-postfix machine for the canonical accepting
final-row relation. The fixed support test is resolved when the
verifier-specific program is constructed. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B L :=
  if Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
      problem.verifierMachine.tm
      (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
        problem.verifierMachine.tm)
      (problem.verifierBooleanHalt true) then
    PostfixConjunction.program.comp
      (VerifierCanonicalTargetBitStreams.program
        problem palette
        (problem.verifierBooleanHalt true))
  else constant B L [(0, 0)]

theorem program_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (formula problem palette source).postfixTokens := by
  by_cases hsupport :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true)
  · simp only [program, formula, dite_eq_left hsupport,
      ite_eq_left hsupport]
    change PostfixConjunction.program.run
      ((VerifierCanonicalTargetBitStreams.program
        problem palette
        (problem.verifierBooleanHalt true)).run source) = _
    rw [VerifierCanonicalTargetBitStreams.program_literals
      problem palette (problem.verifierBooleanHalt true)
      source ⟨hsupport, haltWidth problem source⟩]
    rw [PostfixConjunction.program_run,
      PostfixConjunction.postfixTokens_bigAnd]
    simp only [List.map_map, Function.comp_def]
  · simp [program, formula, hsupport,
      BooleanExpression.postfixTokens]

end Undec.Core.Holant.Problem.VerifierCanonicalFinalRelationPostfix
