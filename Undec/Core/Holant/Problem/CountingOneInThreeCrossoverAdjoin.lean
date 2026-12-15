module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverFormula

/-!
# Adjoining the counted crossover to a numbered formula

The old variables retain their indices. Two chosen variables become the
crossing inputs, while the other fifteen variables belong to the fixed
twelve-clause crossover. This is a formula operation; no planar embedding
or replacement of a crossing site is asserted here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace PositiveOneInThreeCNF

/-- Apply a variable map to the three occurrences of one clause. -/
def mapClause {n m : ℕ} (f : Fin n → Fin m)
    (clause : Fin n × Fin n × Fin n) :
    Fin m × Fin m × Fin m :=
  (f clause.1, f clause.2.1, f clause.2.2)

/-- Variables `0,1` of the fixed crossover are existing variables;
variables `2–16` are fresh. -/
def crossoverVariableMap {n : ℕ} (x y : Fin n)
    (index : Fin 17) : Fin (n + 15) :=
  if index = 0 then Fin.castAdd 15 x
  else if index = 1 then Fin.castAdd 15 y
  else Fin.natAdd n ⟨index.val - 2, by omega⟩

@[simp] theorem crossoverVariableMap_zero {n : ℕ} (x y : Fin n) :
    crossoverVariableMap x y 0 = Fin.castAdd 15 x := by
  simp [crossoverVariableMap]

@[simp] theorem crossoverVariableMap_one {n : ℕ} (x y : Fin n) :
    crossoverVariableMap x y 1 = Fin.castAdd 15 y := by
  simp [crossoverVariableMap]

@[simp] theorem crossoverVariableMap_tail {n : ℕ} (x y : Fin n)
    (j : Fin 15) :
    crossoverVariableMap x y ⟨j.val + 2, by omega⟩ =
      Fin.natAdd n j := by
  apply Fin.ext
  simp [crossoverVariableMap]

/-- The fixed crossover's clauses, with its first two ports attached
to the selected old variables. -/
def crossoverClauses {n : ℕ} (x y : Fin n) :
    List (Fin (n + 15) × Fin (n + 15) × Fin (n + 15)) :=
  oneInThreeCrossoverFormula.clauses.map
    (mapClause (crossoverVariableMap x y))

/-- Adjoin a crossover while keeping all original clause occurrences. -/
def adjoinCrossover (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount) : PositiveOneInThreeCNF where
  varCount := formula.varCount + 15
  clauses := formula.clauses.map (mapClause (Fin.castAdd 15)) ++
    crossoverClauses x y

/-- Satisfaction of an injected clause is satisfaction after
restricting the bit assignment along its variable map. -/
theorem oneInThree_mapClause {n m : ℕ} (f : Fin n → Fin m)
    (clause : Fin n × Fin n × Fin n) (bits : Fin m → Bool) :
    OneInThree (bits (mapClause f clause).1)
      (bits (mapClause f clause).2.1)
      (bits (mapClause f clause).2.2) ↔
    OneInThree ((bits ∘ f) clause.1)
      ((bits ∘ f) clause.2.1)
      ((bits ∘ f) clause.2.2) := by
  rfl

/-- Exact semantics of adjoining the twelve clauses. -/
theorem adjoinCrossover_satisfies_iff
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount)
    (bits : Fin (formula.varCount + 15) → Bool) :
    (formula.adjoinCrossover x y).Satisfies bits ↔
      formula.Satisfies (bits ∘ Fin.castAdd 15) ∧
      oneInThreeCrossoverFormula.Satisfies
        (bits ∘ crossoverVariableMap x y) := by
  constructor
  · intro h
    constructor
    · intro clause hc
      have hmapped := h (mapClause (Fin.castAdd 15) clause)
        (List.mem_append.mpr (Or.inl
          (List.mem_map.mpr ⟨clause, hc, rfl⟩)))
      exact hmapped
    · intro clause hc
      have hmapped := h (mapClause (crossoverVariableMap x y) clause)
        (List.mem_append.mpr (Or.inr
          (List.mem_map.mpr ⟨clause, hc, rfl⟩)))
      exact hmapped
  · rintro ⟨hold, hgadget⟩ clause hc
    change clause ∈
      formula.clauses.map (mapClause (Fin.castAdd 15)) ++
      crossoverClauses x y at hc
    rcases List.mem_append.mp hc with hleft | hright
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hleft
      exact hold old hmem
    · obtain ⟨gadget, hmem, rfl⟩ := List.mem_map.mp hright
      exact hgadget gadget hmem

/-- The canonical extension assigns the fifteen new variables from
the unique satisfying crossover state at the two selected input bits. -/
def extendCrossover {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) : Fin (n + 15) → Bool :=
  Fin.append old (fun j : Fin 15 =>
    oneInThreeCrossoverBitsOfState
      (oneInThreeCrossoverState (old x) (old y))
        ⟨j.val + 2, by omega⟩)

@[simp] theorem extendCrossover_old {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) (i : Fin n) :
    extendCrossover x y old (Fin.castAdd 15 i) = old i := by
  simp [extendCrossover]

@[simp] theorem extendCrossover_new {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) (j : Fin 15) :
    extendCrossover x y old (Fin.natAdd n j) =
      oneInThreeCrossoverBitsOfState
        (oneInThreeCrossoverState (old x) (old y))
          ⟨j.val + 2, by omega⟩ := by
  simp [extendCrossover]

/-- The crossover ports and witness variables in the enlarged formula
are exactly the canonical seventeen-bit satisfying state. -/
theorem extendCrossover_gadget {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) :
    extendCrossover x y old ∘ crossoverVariableMap x y =
      oneInThreeCrossoverBitsOfState
        (oneInThreeCrossoverState (old x) (old y)) := by
  funext index
  fin_cases index <;>
    simp [crossoverVariableMap, oneInThreeCrossoverState,
      extendCrossover_new, extendCrossover_old,
      oneInThreeCrossoverBitsOfState]

theorem extendCrossover_satisfies
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount)
    (old : Fin formula.varCount → Bool)
    (h : formula.Satisfies old) :
    (formula.adjoinCrossover x y).Satisfies
      (extendCrossover x y old) := by
  rw [adjoinCrossover_satisfies_iff]
  constructor
  · simpa [Function.comp_def] using h
  · have hcanonical : oneInThreeCrossoverFormula.Satisfies
        (oneInThreeCrossoverBitsOfState
          (oneInThreeCrossoverState (old x) (old y))) := by
      apply (oneInThreeCrossoverFormula_satisfies_iff _).2
      rw [oneInThreeCrossoverStateOfBits_bitsOfState]
      · exact oneInThreeCrossoverState_valid (old x) (old y)
      · exact (oneInThreeCrossoverState_valid (old x) (old y)).2.2.2.2
    have heq := extendCrossover_gadget x y old
    exact heq.symm ▸ hcanonical

/-- A satisfying enlarged assignment is completely determined by its
restriction to the old variables. -/
theorem adjoinCrossover_unique_over_old
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount)
    (bits : Fin (formula.varCount + 15) → Bool)
    (h : (formula.adjoinCrossover x y).Satisfies bits) :
    extendCrossover x y (bits ∘ Fin.castAdd 15) = bits := by
  have hlocal := (adjoinCrossover_satisfies_iff formula x y bits).1 h |>.2
  let old : Fin formula.varCount → Bool := bits ∘ Fin.castAdd 15
  let gadget : Fin 17 → Bool := bits ∘ crossoverVariableMap x y
  have hports : gadget 0 = old x ∧ gadget 1 = old y := by
    simp [gadget, old]
  let canonical := oneInThreeCrossoverBitsOfState
    (oneInThreeCrossoverState (old x) (old y))
  have hcanonical : oneInThreeCrossoverFormula.Satisfies canonical := by
    apply (oneInThreeCrossoverFormula_satisfies_iff _).2
    rw [oneInThreeCrossoverStateOfBits_bitsOfState]
    · exact oneInThreeCrossoverState_valid (old x) (old y)
    · exact (oneInThreeCrossoverState_valid (old x) (old y)).2.2.2.2
  obtain ⟨unique, _, hunique⟩ :=
    oneInThreeCrossoverFormula_unique_extension (old x) (old y)
  have hgadget : gadget = canonical := by
    have hg := hunique gadget ⟨hports.1, hports.2, hlocal⟩
    have hc := hunique canonical ⟨rfl, rfl, hcanonical⟩
    exact hg.trans hc.symm
  funext index
  induction index using Fin.addCases with
  | left i => simp
  | right j =>
      have hj := congrFun hgadget ⟨j.val + 2, by omega⟩
      simpa [gadget, canonical, old] using hj.symm

/-- The satisfying assignments of the enlarged formula and the old
formula are in canonical bijection. -/
def adjoinCrossoverModelsEquiv
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount) :
    {bits : Fin (formula.varCount + 15) → Bool //
      (formula.adjoinCrossover x y).Satisfies bits} ≃
    {bits : Fin formula.varCount → Bool // formula.Satisfies bits} where
  toFun bits :=
    ⟨bits.val ∘ Fin.castAdd 15,
      (adjoinCrossover_satisfies_iff formula x y bits.val).1
        bits.property |>.1⟩
  invFun old :=
    ⟨extendCrossover x y old.val,
      extendCrossover_satisfies formula x y old.val old.property⟩
  left_inv bits := by
    apply Subtype.ext
    exact adjoinCrossover_unique_over_old formula x y
      bits.val bits.property
  right_inv old := by
    apply Subtype.ext
    funext i
    simp

/-- Adjoining the concrete twelve-clause crossover preserves the
exact number of Boolean models, including all auxiliary variables. -/
theorem adjoinCrossover_count
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount) :
    (formula.adjoinCrossover x y).count = formula.count := by
  classical
  rw [count_eq_card, count_eq_card]
  exact Fintype.card_congr (adjoinCrossoverModelsEquiv formula x y)

end PositiveOneInThreeCNF

end Undec.Core.Holant.Problem
