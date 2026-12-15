module

public import Undec.Core.Holant.Problem.CountingSignedTripleOneInThreeSatisfies

/-!
# Canonical complete assignment for the signed-to-positive compiler

The numbered target word contains the source assignment, one unique
complement witness for each source variable, one unique OR witness for
each source clause, and two pinned bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
namespace SignedTripleCNF

variable (formula : SignedTripleCNF)

def literalValue (source : Fin formula.varCount → Bool)
    (literal : Fin formula.varCount × Bool) : Bool :=
  if literal.2 then source literal.1 else !(source literal.1)

def norWitnessBit (w : NorEqvWitness) (slot : Fin 4) : Bool :=
  if slot = 0 then w.e else if slot = 1 then w.n
  else if slot = 2 then w.i else w.j

def orWitnessBit (w : OrThreeWitness)
    (stage : Fin 3) (slot : Fin 4) : Bool :=
  if stage = 0 then norWitnessBit w.first slot
  else if stage = 1 then norWitnessBit w.second slot
  else norWitnessBit w.third slot

def canonicalNegationBits
    (source : Fin formula.varCount → Bool) :
    Fin (formula.varCount * 4) → Bool :=
  fun index =>
    let pair := (finProdFinEquiv :
      Fin formula.varCount × Fin 4 ≃
        Fin (formula.varCount * 4)).symm index
    norWitnessBit (norEqvWitness (source pair.1)
      (source pair.1)) pair.2

def canonicalClauseBits
    (source : Fin formula.varCount → Bool) :
    Fin (formula.clauses.length * 12) → Bool :=
  fun index =>
    let pair := (finProdFinEquiv :
      Fin formula.clauses.length × Fin 12 ≃
        Fin (formula.clauses.length * 12)).symm index
    let inner := (finProdFinEquiv :
      Fin 3 × Fin 4 ≃ Fin 12).symm pair.2
    let triple := formula.clauseAt pair.1
    let witness := orThreeWitness
      (formula.literalValue source triple.1)
      (formula.literalValue source triple.2.1)
      (formula.literalValue source triple.2.2)
    orWitnessBit witness inner.1 inner.2

def canonicalBits (source : Fin formula.varCount → Bool) :
    Fin formula.positiveVarCount → Bool :=
  Fin.append
    (Fin.append
      (Fin.append source (formula.canonicalNegationBits source))
      (formula.canonicalClauseBits source))
    ![true, false]

theorem canonicalBits_input (source : Fin formula.varCount → Bool)
    (index : Fin formula.varCount) :
    formula.canonicalBits source (formula.inputSlot index) =
      source index := by
  have hslot : formula.inputSlot index =
      Fin.castAdd 2 (Fin.castAdd (formula.clauses.length * 12)
        (Fin.castAdd (formula.varCount * 4) index)) := by
    apply Fin.ext
    rfl
  rw [hslot]
  simp [canonicalBits]

theorem canonicalBits_negation
    (source : Fin formula.varCount → Bool)
    (index : Fin formula.varCount) (slot : Fin 4) :
    formula.canonicalBits source (formula.negationSlot index slot) =
      norWitnessBit (norEqvWitness (source index) (source index)) slot := by
  have hslot : formula.negationSlot index slot =
      Fin.castAdd 2 (Fin.castAdd (formula.clauses.length * 12)
        (Fin.natAdd formula.varCount
          (finProdFinEquiv (index, slot)))) := by
    apply Fin.ext
    simp [negationSlot, finProdFinEquiv]
    omega
  rw [hslot]
  simp [canonicalBits, canonicalNegationBits]

theorem canonicalBits_clause
    (source : Fin formula.varCount → Bool)
    (clause : Fin formula.clauses.length)
    (stage : Fin 3) (slot : Fin 4) :
    formula.canonicalBits source
      (formula.clauseSlot clause stage slot) =
      orWitnessBit
        (orThreeWitness
          (formula.literalValue source (formula.clauseAt clause).1)
          (formula.literalValue source (formula.clauseAt clause).2.1)
          (formula.literalValue source (formula.clauseAt clause).2.2))
        stage slot := by
  have hslot : formula.clauseSlot clause stage slot =
      Fin.castAdd 2 (Fin.natAdd
        (formula.varCount + formula.varCount * 4)
        (finProdFinEquiv
          (clause, finProdFinEquiv (stage, slot)))) := by
    apply Fin.ext
    simp [clauseSlot, finProdFinEquiv]
    omega
  rw [hslot]
  simp [canonicalBits, canonicalClauseBits]

theorem canonicalBits_trueSlot
    (source : Fin formula.varCount → Bool) :
    formula.canonicalBits source formula.trueSlot = true := by
  have hslot : formula.trueSlot =
      Fin.natAdd (formula.varCount + formula.varCount * 4 +
        formula.clauses.length * 12) (0 : Fin 2) := by
    apply Fin.ext
    simp [trueSlot, positiveVarCount]
  rw [hslot]
  simp [canonicalBits]

theorem canonicalBits_falseSlot
    (source : Fin formula.varCount → Bool) :
    formula.canonicalBits source formula.falseSlot = false := by
  have hslot : formula.falseSlot =
      Fin.natAdd (formula.varCount + formula.varCount * 4 +
        formula.clauses.length * 12) (1 : Fin 2) := by
    apply Fin.ext
    simp [falseSlot, positiveVarCount]
  rw [hslot]
  simp [canonicalBits]

theorem canonicalBits_negationWitness
    (source : Fin formula.varCount → Bool)
    (index : Fin formula.varCount) :
    formula.negationWitness (formula.canonicalBits source) index =
      norEqvWitness (source index) (source index) := by
  simp [negationWitness, formula.canonicalBits_negation,
    norWitnessBit]

theorem canonicalBits_clauseWitness
    (source : Fin formula.varCount → Bool)
    (clause : Fin formula.clauses.length) :
    formula.clauseWitness (formula.canonicalBits source) clause =
      orThreeWitness
        (formula.literalValue source (formula.clauseAt clause).1)
        (formula.literalValue source (formula.clauseAt clause).2.1)
        (formula.literalValue source (formula.clauseAt clause).2.2) := by
  simp [clauseWitness, formula.canonicalBits_clause,
    orWitnessBit, norWitnessBit]

theorem canonicalBits_literalSlot
    (source : Fin formula.varCount → Bool)
    (literal : Fin formula.varCount × Bool) :
    formula.canonicalBits source (formula.literalSlot literal) =
      formula.literalValue source literal := by
  by_cases hsign : literal.2 = true
  · simp [literalSlot, literalValue, hsign,
      formula.canonicalBits_input]
  · have hfalse : literal.2 = false := Bool.eq_false_of_not_eq_true hsign
    simp [literalSlot, literalValue, hfalse,
      formula.canonicalBits_negation, norWitnessBit,
      norEqvWitness]

theorem literalValue_eq_true_iff
    (source : Fin formula.varCount → Bool)
    (literal : Fin formula.varCount × Bool) :
    formula.literalValue source literal = true ↔
      source literal.1 = literal.2 := by
  cases h : literal.2 <;> cases hb : source literal.1 <;>
    simp [literalValue, h, hb]

theorem satisfies_iff_clause_disjunctions
    (source : Fin formula.varCount → Bool) :
    formula.Satisfies source ↔
      ∀ clause : Fin formula.clauses.length,
        (formula.literalValue source (formula.clauseAt clause).1 ||
          formula.literalValue source (formula.clauseAt clause).2.1 ||
          formula.literalValue source (formula.clauseAt clause).2.2) = true := by
  unfold Satisfies
  constructor
  · intro h clause
    have hclause := h (formula.clauseAt clause)
      (List.get_mem formula.clauses clause)
    simpa [clauseAt, Bool.or_eq_true_eq_eq_true_or_eq_true, or_assoc,
      formula.literalValue_eq_true_iff] using hclause
  · intro h triple hmember
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hmember
    have hclause := h index
    simpa [clauseAt, Bool.or_eq_true_eq_eq_true_or_eq_true, or_assoc,
      formula.literalValue_eq_true_iff] using hclause

/-- The one canonical positive target assignment is accepted exactly
when the signed source assignment is accepted. -/
theorem canonicalBits_satisfies_iff
    (source : Fin formula.varCount → Bool) :
    formula.positiveFormula.Satisfies
      (formula.canonicalBits source) ↔
      formula.Satisfies source := by
  rw [formula.positiveFormula_satisfies_iff_blocks,
    formula.satisfies_iff_clause_disjunctions]
  simp [formula.canonicalBits_trueSlot,
    formula.canonicalBits_falseSlot,
    formula.canonicalBits_negationWitness,
    formula.canonicalBits_clauseWitness,
    formula.canonicalBits_input,
    formula.canonicalBits_literalSlot,
    norEqvValid_iff, orThreeValid_iff]

def sourceOf (bits : Fin formula.positiveVarCount → Bool) :
    Fin formula.varCount → Bool :=
  fun sourceVar => bits (formula.inputSlot sourceVar)

theorem sourceOf_canonicalBits
    (source : Fin formula.varCount → Bool) :
    formula.sourceOf (formula.canonicalBits source) = source := by
  funext index
  exact formula.canonicalBits_input source index

theorem validBits_negationWitness
    (bits : Fin formula.positiveVarCount → Bool)
    (hvalid : formula.positiveFormula.Satisfies bits)
    (index : Fin formula.varCount) :
    formula.negationWitness bits index =
      norEqvWitness (formula.sourceOf bits index)
        (formula.sourceOf bits index) := by
  have hblocks :=
    (formula.positiveFormula_satisfies_iff_blocks bits).mp hvalid
  exact (norEqvValid_iff _ _ _).mp (hblocks.2.2.1 index)

theorem validBits_literalSlot
    (bits : Fin formula.positiveVarCount → Bool)
    (hvalid : formula.positiveFormula.Satisfies bits)
    (literal : Fin formula.varCount × Bool) :
    bits (formula.literalSlot literal) =
      formula.literalValue (formula.sourceOf bits) literal := by
  by_cases hsign : literal.2 = true
  · simp [literalSlot, literalValue, sourceOf, hsign]
  · have hfalse : literal.2 = false := Bool.eq_false_of_not_eq_true hsign
    have hw := formula.validBits_negationWitness bits hvalid literal.1
    have hn := congrArg NorEqvWitness.n hw
    simpa [literalSlot, literalValue, hfalse,
      negationWitness, norEqvWitness] using hn

theorem validBits_clauseWitness
    (bits : Fin formula.positiveVarCount → Bool)
    (hvalid : formula.positiveFormula.Satisfies bits)
    (clause : Fin formula.clauses.length) :
    formula.clauseWitness bits clause =
      orThreeWitness
        (formula.literalValue (formula.sourceOf bits)
          (formula.clauseAt clause).1)
        (formula.literalValue (formula.sourceOf bits)
          (formula.clauseAt clause).2.1)
        (formula.literalValue (formula.sourceOf bits)
          (formula.clauseAt clause).2.2) := by
  have hblocks :=
    (formula.positiveFormula_satisfies_iff_blocks bits).mp hvalid
  have hw := (orThreeValid_iff _ _ _ _).mp
    (hblocks.2.2.2 clause)
  simpa only [formula.validBits_literalSlot bits hvalid] using hw.2

theorem validBits_sourceSatisfies
    (bits : Fin formula.positiveVarCount → Bool)
    (hvalid : formula.positiveFormula.Satisfies bits) :
    formula.Satisfies (formula.sourceOf bits) := by
  rw [formula.satisfies_iff_clause_disjunctions]
  intro clause
  have hblocks :=
    (formula.positiveFormula_satisfies_iff_blocks bits).mp hvalid
  have hw := (orThreeValid_iff _ _ _ _).mp
    (hblocks.2.2.2 clause)
  simpa only [formula.validBits_literalSlot bits hvalid] using hw.1

private theorem negationWitness_coordinate
    (bits : Fin formula.positiveVarCount → Bool)
    (index : Fin formula.varCount) (slot : Fin 4) :
    bits (formula.negationSlot index slot) =
      norWitnessBit (formula.negationWitness bits index) slot := by
  fin_cases slot <;>
    rfl

private theorem clauseWitness_coordinate
    (bits : Fin formula.positiveVarCount → Bool)
    (clause : Fin formula.clauses.length)
    (stage : Fin 3) (slot : Fin 4) :
    bits (formula.clauseSlot clause stage slot) =
      orWitnessBit (formula.clauseWitness bits clause) stage slot := by
  fin_cases stage <;> fin_cases slot <;>
    rfl

/-- A valid target assignment is fully determined by its original
source-variable coordinates. This includes unused source variables. -/
theorem validBits_eq_canonicalBits
    (bits : Fin formula.positiveVarCount → Bool)
    (hvalid : formula.positiveFormula.Satisfies bits) :
    bits = formula.canonicalBits (formula.sourceOf bits) := by
  have hblocks :=
    (formula.positiveFormula_satisfies_iff_blocks bits).mp hvalid
  funext slot
  by_cases hsource : slot.val < formula.varCount
  · let sourceVar : Fin formula.varCount := ⟨slot.val, hsource⟩
    have hslot : slot = formula.inputSlot sourceVar := by
      apply Fin.ext
      rfl
    rw [hslot, formula.canonicalBits_input]
    rfl
  by_cases hneg : slot.val <
      formula.varCount + formula.varCount * 4
  · let offset : Fin (formula.varCount * 4) :=
      ⟨slot.val - formula.varCount, by omega⟩
    let pair := (finProdFinEquiv :
      Fin formula.varCount × Fin 4 ≃
        Fin (formula.varCount * 4)).symm offset
    have hpair : offset = finProdFinEquiv pair := by
      exact ((finProdFinEquiv :
        Fin formula.varCount × Fin 4 ≃
          Fin (formula.varCount * 4)).apply_symm_apply offset).symm
    have hslot : slot = formula.negationSlot pair.1 pair.2 := by
      apply Fin.ext
      have hp := congrArg Fin.val hpair
      change offset.val = pair.2.val + 4 * pair.1.val at hp
      dsimp only [offset, Fin.val_mk] at hp
      simp only [negationSlot, Fin.val_mk]
      omega
    rw [hslot, formula.negationWitness_coordinate bits pair.1 pair.2,
      formula.validBits_negationWitness bits hvalid,
      formula.canonicalBits_negation]
  by_cases hclause : slot.val < formula.varCount +
      formula.varCount * 4 + formula.clauses.length * 12
  · let offset : Fin (formula.clauses.length * 12) :=
      ⟨slot.val - (formula.varCount + formula.varCount * 4),
        by omega⟩
    let pair := (finProdFinEquiv :
      Fin formula.clauses.length × Fin 12 ≃
        Fin (formula.clauses.length * 12)).symm offset
    let inner := (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).symm pair.2
    have hpair : offset = finProdFinEquiv
        (pair.1, finProdFinEquiv (inner.1, inner.2)) := by
      have houter : offset = finProdFinEquiv pair :=
        ((finProdFinEquiv :
          Fin formula.clauses.length × Fin 12 ≃
            Fin (formula.clauses.length * 12)).apply_symm_apply offset).symm
      have hinner : pair.2 = finProdFinEquiv inner :=
        ((finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12).apply_symm_apply pair.2).symm
      exact houter.trans (congrArg
        (fun j : Fin 12 => finProdFinEquiv (pair.1, j)) hinner)
    have hslot : slot = formula.clauseSlot pair.1 inner.1 inner.2 := by
      apply Fin.ext
      have hp := congrArg Fin.val hpair
      change offset.val =
        (inner.2.val + 4 * inner.1.val) + 12 * pair.1.val at hp
      dsimp only [offset, Fin.val_mk] at hp
      simp only [clauseSlot, Fin.val_mk]
      omega
    rw [hslot, formula.clauseWitness_coordinate bits pair.1 inner.1 inner.2,
      formula.validBits_clauseWitness bits hvalid,
      formula.canonicalBits_clause]
  by_cases hpin : slot.val = formula.varCount +
      formula.varCount * 4 + formula.clauses.length * 12
  · have hslot : slot = formula.trueSlot := by
      apply Fin.ext
      simp [trueSlot, positiveVarCount]
      omega
    rw [hslot, formula.canonicalBits_trueSlot]
    exact hblocks.1
  · have hslot : slot = formula.falseSlot := by
      apply Fin.ext
      simp [falseSlot, positiveVarCount]
      have hbound := slot.isLt
      unfold positiveVarCount at hbound
      omega
    rw [hslot, formula.canonicalBits_falseSlot]
    exact hblocks.2.1

/-- The complete target models and signed source models have an
explicit inverse pair, including formulas with repeated literals and
unused variables. -/
def positiveModelsEquivSignedModels :
    {bits : Fin formula.positiveVarCount → Bool //
      formula.positiveFormula.Satisfies bits} ≃
    {source : Fin formula.varCount → Bool //
      formula.Satisfies source} where
  toFun bits := ⟨formula.sourceOf bits.1,
    formula.validBits_sourceSatisfies bits.1 bits.2⟩
  invFun source := ⟨formula.canonicalBits source.1,
    (formula.canonicalBits_satisfies_iff source.1).mpr source.2⟩
  left_inv bits := by
    apply Subtype.ext
    exact (formula.validBits_eq_canonicalBits bits.1 bits.2).symm
  right_inv source := by
    apply Subtype.ext
    exact formula.sourceOf_canonicalBits source.1

theorem count_eq_card (formula : SignedTripleCNF) :
    formula.count =
      Fintype.card {source : Fin formula.varCount → Bool //
        formula.Satisfies source} := by
  classical
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter]

/-- The exact-width signed-to-positive one-in-three compiler is
parsimonious, with its complete auxiliary assignment counted once. -/
theorem positiveFormula_count (formula : SignedTripleCNF) :
    formula.positiveFormula.count = formula.count := by
  classical
  calc
    formula.positiveFormula.count =
        Fintype.card {bits : Fin formula.positiveFormula.varCount → Bool //
          formula.positiveFormula.Satisfies bits} :=
      formula.positiveFormula.count_eq_card
    _ = Fintype.card {source : Fin formula.varCount → Bool //
          formula.Satisfies source} :=
      Fintype.card_congr formula.positiveModelsEquivSignedModels
    _ = formula.count := formula.count_eq_card.symm

end SignedTripleCNF

namespace ThreeCNF.ExactThreeCNF

/-- Exact-width signed CNF has a literal parsimonious positive
one-in-three target, before the separate planarization stage. -/
theorem positiveOneInThree_count
    (formula : ThreeCNF.ExactThreeCNF) :
    formula.signedTripleView.positiveFormula.count =
      formula.count :=
  (formula.signedTripleView.positiveFormula_count).trans
    formula.signedTripleView_count

end ThreeCNF.ExactThreeCNF

end Undec.Core.Holant.Problem
