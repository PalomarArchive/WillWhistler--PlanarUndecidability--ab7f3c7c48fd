module

public import Undec.Core.Holant.Problem.CountingSignedTripleOneInThreeLayout

/-!
# Local clause laws for the positive one-in-three compiler

The numbered blocks are checked against the abstract unique-extension
NOR-EQV and OR3 relations. These are literal statements about the
positive formula's ordered variable indices.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace SignedTripleCNF

variable (formula : SignedTripleCNF)

def rowValid
    (bits : Fin formula.positiveVarCount → Bool)
    (row : Fin formula.positiveVarCount ×
      Fin formula.positiveVarCount × Fin formula.positiveVarCount) : Prop :=
  OneInThree (bits row.1) (bits row.2.1) (bits row.2.2)

/-- The three actual positive clauses for one source variable are
exactly the NOR-EQV relation computing its complement. -/
theorem negationClauses_valid_iff
    (bits : Fin formula.positiveVarCount → Bool)
    (sourceVar : Fin formula.varCount) :
    (∀ row ∈ formula.negationClauses sourceVar,
      formula.rowValid bits row) ↔
      NorEqvValid (bits (formula.inputSlot sourceVar))
        (bits (formula.inputSlot sourceVar))
        (formula.negationWitness bits sourceVar) := by
  simp [negationClauses, rowValid, NorEqvValid,
    negationWitness]

/-- The ten positive clauses for one signed source clause compute
its three-input OR and pin the final NOR output false. -/
theorem clauseClauses_valid_iff
    (bits : Fin formula.positiveVarCount → Bool)
    (clause : Fin formula.clauses.length)
    (htrue : bits formula.trueSlot = true) :
    (∀ row ∈ formula.clauseClauses clause,
      formula.rowValid bits row) ↔
      OrThreeValid
        (bits (formula.literalSlot (formula.clauseAt clause).1))
        (bits (formula.literalSlot (formula.clauseAt clause).2.1))
        (bits (formula.literalSlot (formula.clauseAt clause).2.2))
        (formula.clauseWitness bits clause) := by
  simp [clauseClauses, rowValid, OrThreeValid, NorEqvValid,
    clauseWitness, oneInThree_pin_iff, htrue, and_assoc]

end SignedTripleCNF

end Undec.Core.Holant.Problem
