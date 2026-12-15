module

public import Undec.Core.Holant.Problem.CountingSignedTripleOneInThreeBlocks

/-!
# Satisfaction of the complete signed-to-positive clause compiler

The public positive formula is split into its one pin, all complement
blocks, and all three-input clause blocks. Its semantic theorem keeps
the concrete numbered block predicates visible for later uniqueness
and source-paid writer proofs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace SignedTripleCNF

variable (formula : SignedTripleCNF)

private theorem forall_mem_flatten_ofFn
    {α : Type} {count : ℕ}
    (blocks : Fin count → List α) (P : α → Prop) :
    (∀ value ∈ (List.ofFn blocks).flatten, P value) ↔
      ∀ index, ∀ value ∈ blocks index, P value := by
  constructor
  · intro h index value hvalue
    exact h value (List.mem_flatten.mpr
      ⟨blocks index, List.mem_ofFn.mpr ⟨index, rfl⟩,
        hvalue⟩)
  · intro h value hvalue
    obtain ⟨block, hblock, hmem⟩ := List.mem_flatten.mp hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hblock
    exact h index value hmem

/-- Literal decomposition of the positive formula's complete clause
list into its one pin and its two families of blocks. -/
private theorem positiveFormula_satisfies_iff_rows
    (bits : Fin formula.positiveVarCount → Bool) :
    formula.positiveFormula.Satisfies bits ↔
      OneInThree (bits formula.trueSlot)
        (bits formula.falseSlot) (bits formula.falseSlot) ∧
      (∀ sourceVar : Fin formula.varCount,
        ∀ row ∈ formula.negationClauses sourceVar,
          formula.rowValid bits row) ∧
      (∀ clause : Fin formula.clauses.length,
        ∀ row ∈ formula.clauseClauses clause,
          formula.rowValid bits row) := by
  change (∀ row ∈
      [(formula.trueSlot, formula.falseSlot, formula.falseSlot)] ++
        (List.ofFn (fun sourceVar : Fin formula.varCount =>
          formula.negationClauses sourceVar)).flatten ++
        (List.ofFn (fun clause : Fin formula.clauses.length =>
          formula.clauseClauses clause)).flatten,
      formula.rowValid bits row) ↔ _
  rw [List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_singleton,
    forall_mem_flatten_ofFn, forall_mem_flatten_ofFn]
  simp only [rowValid, and_assoc]

/-- Exact relation on every complete positive target assignment.
The complement and clause witness blocks have their unique intended
NOR meanings, and the global pins are fixed. -/
theorem positiveFormula_satisfies_iff_blocks
    (bits : Fin formula.positiveVarCount → Bool) :
    formula.positiveFormula.Satisfies bits ↔
      bits formula.trueSlot = true ∧
      bits formula.falseSlot = false ∧
      (∀ sourceVar : Fin formula.varCount,
        NorEqvValid (bits (formula.inputSlot sourceVar))
          (bits (formula.inputSlot sourceVar))
          (formula.negationWitness bits sourceVar)) ∧
      (∀ clause : Fin formula.clauses.length,
        OrThreeValid
          (bits (formula.literalSlot (formula.clauseAt clause).1))
          (bits (formula.literalSlot (formula.clauseAt clause).2.1))
          (bits (formula.literalSlot (formula.clauseAt clause).2.2))
          (formula.clauseWitness bits clause)) := by
  rw [formula.positiveFormula_satisfies_iff_rows bits]
  constructor
  · rintro ⟨hpin, hneg, hclause⟩
    obtain ⟨htrue, hfalse⟩ :=
      (oneInThree_pin_iff _ _).mp hpin
    refine ⟨htrue, hfalse, ?_, ?_⟩
    · intro sourceVar
      exact (formula.negationClauses_valid_iff bits sourceVar).mp
        (hneg sourceVar)
    · intro clause
      exact (formula.clauseClauses_valid_iff bits clause htrue).mp
        (hclause clause)
  · rintro ⟨htrue, hfalse, hneg, hclause⟩
    refine ⟨(oneInThree_pin_iff _ _).mpr ⟨htrue, hfalse⟩,
      ?_, ?_⟩
    · intro sourceVar
      exact (formula.negationClauses_valid_iff bits sourceVar).mpr
        (hneg sourceVar)
    · intro clause
      exact (formula.clauseClauses_valid_iff bits clause htrue).mpr
        (hclause clause)

end SignedTripleCNF

end Undec.Core.Holant.Problem
