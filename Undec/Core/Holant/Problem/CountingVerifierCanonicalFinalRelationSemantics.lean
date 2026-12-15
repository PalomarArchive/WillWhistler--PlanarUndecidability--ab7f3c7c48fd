module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalFinalRelationPostfix
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExplicitBitList
public import Undec.Core.Holant.Problem.CountingTM2TargetRowCircuit

/-!
# Semantics of the direct canonical accepting final-row formula

The physical printer uses a source-paid explicit list of one-hot bits.
Its conjunction tests exactly the accepting halt row, including the
unsupported-target false case. This proof needs only coverage of the
explicit list; its order need not coincide with the older chosen
`Fintype.equivFin` order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalFinalRelationSemantics

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2CanonicalTargetLiteral
open Undec.Core.Holant.Problem.VerifierCanonicalExplicitBitList
open Undec.Core.Holant.Problem.BooleanExpression

theorem literal_eval
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (target cfg : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    (literal tm palette width target bit).eval
        (palette.vector width cfg) =
      decide (bits tm width cfg bit =
        bits tm width target bit) := by
  cases htarget : bits tm width target bit <;>
    simp [literal, htarget, BooleanExpression.eval,
      Palette.vector_wire]

/-- Exact recognition of the supported accepting halt row on any
well-formed bounded canonical input row. -/
theorem formula_correct_of_support
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (hsupport :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true))
    (cfg : BoundedCfg problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)) :
    (VerifierCanonicalFinalRelationPostfix.formula
      problem palette source).eval
        (palette.vector _ cfg) = true ↔
      cfg.val = problem.verifierBooleanHalt true := by
  have hbounded :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true) ∧
      ∀ k : problem.verifierMachine.tm.K,
        ((problem.verifierBooleanHalt true).stk k).length ≤
          problem.verifierStackPolynomial.eval source.length :=
    ⟨hsupport, VerifierCanonicalFinalRelationPostfix.haltWidth
      problem source⟩
  rw [VerifierCanonicalFinalRelationPostfix.formula,
    dite_eq_left hsupport]
  rw [VerifierCanonicalExplicitBitList.bigAnd_eval_true_iff]
  constructor
  · intro hall
    have heq : cfg =
        (⟨problem.verifierBooleanHalt true, hbounded⟩ :
          BoundedCfg problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)) := by
      apply bits_injective problem.verifierMachine.tm _
      funext bit
      have hterm := hall bit
      rw [literal_eval] at hterm
      exact of_decide_eq_true hterm
    exact congrArg Subtype.val heq
  · intro heq bit
    have hcfg : cfg =
        (⟨problem.verifierBooleanHalt true, hbounded⟩ :
          BoundedCfg problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)) := by
      exact Subtype.ext heq
    subst cfg
    rw [literal_eval]
    simp

/-- The unsupported fixed target is rejected, exactly as in the
official bounded-target relation. -/
theorem formula_correct
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (cfg : BoundedCfg problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)) :
    (VerifierCanonicalFinalRelationPostfix.formula
      problem palette source).eval
        (palette.vector _ cfg) = true ↔
      cfg.val = problem.verifierBooleanHalt true := by
  by_cases hsupport :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true)
  · exact formula_correct_of_support problem palette source
      hsupport cfg
  · simp only [VerifierCanonicalFinalRelationPostfix.formula,
      dite_eq_right hsupport, BooleanExpression.eval,
      Bool.false_eq_true, false_iff]
    intro heq
    apply hsupport
    rw [← heq]
    exact cfg.property.1

end Undec.Core.Holant.Problem.VerifierCanonicalFinalRelationSemantics
