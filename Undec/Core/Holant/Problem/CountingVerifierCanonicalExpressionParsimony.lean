module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalTableauCount
public import Undec.Core.Holant.Problem.CountingExactThreeCNF
public import Undec.Core.Holant.Problem.CountingBooleanExpressionCompiler

/-!
# Parsimony for a canonical verifier expression

A source-uniform printer may build a Boolean expression directly on
the canonical row-major tableau coordinates.  Its only semantic
obligation is pointwise agreement with the transported verifier
circuit.  This theorem then supplies exact source-count equality for
the expression's parsimonious exact-three-CNF target.

This is a semantic comparison theorem.  The construction and cost
bound for such a printer are separate obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex

/-- A Boolean expression over explicit canonical flat tableau wires
has the public counting problem's count whenever it tests exactly the
same assignments as the canonical verifier tableau. -/
theorem CountingProblem.count_eq_canonicalExpressionExactThreeCNF
    (problem : CountingProblem)
    (palette : Undec.Core.Holant.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool)
    (expr : BooleanExpression
      (problem.witnessLength.eval source.length +
        (problem.verifierTimePolynomial.eval source.length + 1) *
          palette.dimension
            (problem.verifierStackPolynomial.eval source.length)))
    (hsem : ∀ assignment,
      expr.eval assignment =
        (problem.verifierWholeTableauCircuit source).2.eval
          ((palette.flatEquiv
            (problem.witnessLength.eval source.length)
            (problem.verifierTimePolynomial.eval source.length)
            (problem.verifierStackPolynomial.eval source.length)).symm
              assignment)) :
    problem.count source =
      (BooleanExpression.closedCircuit expr).2.toThreeCNF.exactify.count := by
  have hcanonical : problem.count source =
      Fintype.card
        {assignment : Fin
          (problem.witnessLength.eval source.length +
            (problem.verifierTimePolynomial.eval source.length + 1) *
              palette.dimension
                (problem.verifierStackPolynomial.eval source.length)) → Bool //
          expr.eval assignment = true} := by
    rw [problem.count_eq_canonicalTableau palette source]
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (by
      intro assignment
      simpa using congrArg (fun value : Bool => value = true)
        (hsem assignment).symm |>.to_iff)
  rw [hcanonical,
    (BooleanExpression.closedCircuit expr).2.count_toExactThreeCNF]
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (by
    intro assignment
    simpa using congrArg (fun value : Bool => value = true)
      (BooleanExpression.closedCircuit_correct expr assignment).symm |>.to_iff)

end Undec.Core.Holant.Statement
