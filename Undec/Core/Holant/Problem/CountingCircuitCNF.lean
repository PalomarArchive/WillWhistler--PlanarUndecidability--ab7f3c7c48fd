module

public import Undec.Core.Holant.Problem.CountingSequentialCircuit

/-!
# Parsimonious local CNF for a sequential Boolean circuit

Each gate equation is represented by clauses of width at most three.
The output clause selects accepting assignments. The semantic theorem
shows that a complete assignment satisfies these clauses exactly when
its gate variables are the circuit's unique consistent extension.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

abbrev CircuitVariable (inputs gates : ℕ) :=
  Fin inputs ⊕ Fin gates

/-- A signed occurrence of an external-input or auxiliary-gate bit. -/
structure CircuitLiteral (inputs gates : ℕ) where
  wire : CircuitVariable inputs gates
  positive : Bool
  deriving DecidableEq

namespace CircuitLiteral

def holds {inputs gates : ℕ} (literal : CircuitLiteral inputs gates)
    (assignment : CircuitVariable inputs gates → Bool) : Prop :=
  assignment literal.wire = literal.positive

end CircuitLiteral

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

def positive (wire : CircuitVariable inputs gates) :
    CircuitLiteral inputs gates := ⟨wire, true⟩

def negative (wire : CircuitVariable inputs gates) :
    CircuitLiteral inputs gates := ⟨wire, false⟩

/-- A disjunctive clause and a conjunctive list of clauses. -/
def ClauseHolds (assignment : CircuitVariable inputs gates → Bool)
    (clause : List (CircuitLiteral inputs gates)) : Prop :=
  ∃ literal ∈ clause, literal.holds assignment

def CNFHolds (assignment : CircuitVariable inputs gates → Bool)
    (cnf : List (List (CircuitLiteral inputs gates))) : Prop :=
  ∀ clause ∈ cnf, ClauseHolds assignment clause

/-- One Tseitin equation in clauses of width at most three. -/
def gateClauses (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) : List (List (CircuitLiteral inputs gates)) :=
  let out := Sum.inr index
  match circuit.gate index with
  | .falseGate => [[negative out]]
  | .trueGate => [[positive out]]
  | .input input =>
      [[negative out, positive (Sum.inl input)],
       [positive out, negative (Sum.inl input)]]
  | .neg earlier =>
      let prior := Sum.inr
        (⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩ : Fin gates)
      [[negative out, negative prior],
       [positive out, positive prior]]
  | .conj first second =>
      let priorFirst := Sum.inr
        (⟨first.val, Nat.lt_trans first.isLt index.isLt⟩ : Fin gates)
      let priorSecond := Sum.inr
        (⟨second.val, Nat.lt_trans second.isLt index.isLt⟩ : Fin gates)
      [[negative out, positive priorFirst],
       [negative out, positive priorSecond],
       [positive out, negative priorFirst, negative priorSecond]]

/-- The local clauses have exactly the gate equation as their models. -/
theorem gateClauses_correct
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates)
    (input : Fin inputs → Bool) (values : Fin gates → Bool) :
    CNFHolds (Sum.elim input values) (circuit.gateClauses index) ↔
      values index = (circuit.gate index).eval input (fun earlier =>
        values ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩) := by
  cases hgate : circuit.gate index with
  | falseGate =>
      simp [gateClauses, CNFHolds, ClauseHolds, CircuitLiteral.holds,
        SequentialBooleanGate.eval, hgate, negative]
  | trueGate =>
      simp [gateClauses, CNFHolds, ClauseHolds, CircuitLiteral.holds,
        SequentialBooleanGate.eval, hgate, positive]
  | input x =>
      cases hv : values index <;> cases hx : input x <;>
        simp [gateClauses, CNFHolds, ClauseHolds, CircuitLiteral.holds,
          SequentialBooleanGate.eval, hgate, positive, negative, hv, hx]
  | neg earlier =>
      cases hv : values index <;>
        cases hp : values ⟨earlier.val,
          Nat.lt_trans earlier.isLt index.isLt⟩ <;>
        simp [gateClauses, CNFHolds, ClauseHolds, CircuitLiteral.holds,
          SequentialBooleanGate.eval, hgate, positive, negative, hv, hp]
  | conj first second =>
      cases hv : values index <;>
        cases hf : values ⟨first.val,
          Nat.lt_trans first.isLt index.isLt⟩ <;>
        cases hs : values ⟨second.val,
          Nat.lt_trans second.isLt index.isLt⟩ <;>
        simp [gateClauses, CNFHolds, ClauseHolds, CircuitLiteral.holds,
          SequentialBooleanGate.eval, hgate, positive, negative, hv, hf, hs]

/-- All local gate clauses, followed by a positive output unit clause. -/
def cnf (circuit : SequentialBooleanCircuit inputs gates) :
    List (List (CircuitLiteral inputs gates)) :=
  (List.ofFn fun index : Fin gates => circuit.gateClauses index).flatten ++
    [[positive (Sum.inr circuit.output)]]

/-- Every local gate clause uses at most three literal occurrences. -/
theorem gateClauses_width_le
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) (clause : List (CircuitLiteral inputs gates))
    (hclause : clause ∈ circuit.gateClauses index) :
    clause.length ≤ 3 := by
  cases hgate : circuit.gate index with
  | falseGate => simp [gateClauses, hgate] at hclause; simp [hclause]
  | trueGate => simp [gateClauses, hgate] at hclause; simp [hclause]
  | input x =>
      simp [gateClauses, hgate] at hclause
      rcases hclause with rfl | rfl <;> simp
  | neg earlier =>
      simp [gateClauses, hgate] at hclause
      rcases hclause with rfl | rfl <;> simp
  | conj first second =>
      simp [gateClauses, hgate] at hclause
      rcases hclause with rfl | rfl | rfl <;> simp

/-- A gate contributes at most three clauses. -/
theorem gateClauses_length_le
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) :
    (circuit.gateClauses index).length ≤ 3 := by
  cases hgate : circuit.gate index <;>
    simp [gateClauses, hgate]

/-- The entire accepting formula is a CNF of width at most three. -/
theorem cnf_clause_width_le
    (circuit : SequentialBooleanCircuit inputs gates)
    (clause : List (CircuitLiteral inputs gates))
    (hclause : clause ∈ circuit.cnf) :
    clause.length ≤ 3 := by
  unfold cnf at hclause
  rcases List.mem_append.mp hclause with hgate | houtput
  · obtain ⟨word, hword, hmem⟩ := List.mem_flatten.mp hgate
    obtain ⟨index, rfl⟩ := (List.mem_ofFn' _ _).mp hword
    exact circuit.gateClauses_width_le index clause hmem
  · rcases List.mem_singleton.mp houtput with rfl
    simp

/-- The whole CNF has at most three clauses per gate and one output
unit clause. This is a source-size bound before byte serialization. -/
theorem cnf_length_le
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.cnf.length ≤ 3 * gates + 1 := by
  let words := List.ofFn fun index : Fin gates => circuit.gateClauses index
  have hbound : ∀ length ∈ words.map List.length, length ≤ 3 := by
    intro length hlength
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hlength
    obtain ⟨index, rfl⟩ := (List.mem_ofFn' _ _).mp hword
    exact circuit.gateClauses_length_le index
  have hsum : (words.map List.length).sum ≤ words.length * 3 := by
    have h := List.sum_le_length_nsmul (words.map List.length) 3 hbound
    simpa [nsmul_eq_mul] using h
  have hwords : words.length = gates := by simp [words]
  have hflat : words.flatten.length = (words.map List.length).sum := by
    simp
  simp only [cnf, List.length_append, List.length_singleton]
  change words.flatten.length + 1 ≤ 3 * gates + 1
  omega

/-- The total literal-occurrence count is linear in the gate count. -/
theorem cnf_literalCount_le
    (circuit : SequentialBooleanCircuit inputs gates) :
    (circuit.cnf.map List.length).sum ≤ 9 * gates + 3 := by
  have hbound : ∀ length ∈ circuit.cnf.map List.length,
      length ≤ 3 := by
    intro length hlength
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hlength
    exact circuit.cnf_clause_width_le clause hclause
  have hsum : (circuit.cnf.map List.length).sum ≤
      circuit.cnf.length * 3 := by
    have h := List.sum_le_length_nsmul
      (circuit.cnf.map List.length) 3 hbound
    simpa [nsmul_eq_mul] using h
  have hlength := circuit.cnf_length_le
  omega

private theorem cnfHolds_append
    (assignment : CircuitVariable inputs gates → Bool)
    (first second : List (List (CircuitLiteral inputs gates))) :
    CNFHolds assignment (first ++ second) ↔
      CNFHolds assignment first ∧ CNFHolds assignment second := by
  constructor
  · intro hall
    constructor
    · intro clause hclause
      exact hall clause (List.mem_append.mpr (Or.inl hclause))
    · intro clause hclause
      exact hall clause (List.mem_append.mpr (Or.inr hclause))
  · rintro ⟨hfirst, hsecond⟩ clause hclause
    rcases List.mem_append.mp hclause with hmem | hmem
    · exact hfirst clause hmem
    · exact hsecond clause hmem

private theorem cnfHolds_gateWords
    (circuit : SequentialBooleanCircuit inputs gates)
    (assignment : CircuitVariable inputs gates → Bool) :
    CNFHolds assignment
      (List.ofFn fun index : Fin gates => circuit.gateClauses index).flatten ↔
      ∀ index, CNFHolds assignment (circuit.gateClauses index) := by
  constructor
  · intro hall index clause hclause
    apply hall clause
    apply List.mem_flatten.mpr
    exact ⟨circuit.gateClauses index, by simp, hclause⟩
  · intro hall clause hclause
    obtain ⟨word, hword, hmem⟩ := List.mem_flatten.mp hclause
    obtain ⟨index, rfl⟩ := (List.mem_ofFn' _ _).mp hword
    exact hall index clause hmem

/-- CNF satisfaction is precisely local consistency plus the output
equation. No auxiliary assignment count is hidden in this equivalence. -/
theorem cnf_correct
    (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) (values : Fin gates → Bool) :
    CNFHolds (Sum.elim input values) circuit.cnf ↔
      circuit.Consistent input values ∧
        values circuit.output = true := by
  rw [cnf, cnfHolds_append, cnfHolds_gateWords]
  have houtput :
      CNFHolds (Sum.elim input values)
        [[positive (Sum.inr circuit.output)]] ↔
        values circuit.output = true := by
    simp [CNFHolds, ClauseHolds, CircuitLiteral.holds, positive]
  rw [houtput]
  constructor
  · rintro ⟨hall, houtput⟩
    exact ⟨fun index =>
      (circuit.gateClauses_correct index input values).mp
        (hall index), houtput⟩
  · rintro ⟨hconsistent, houtput⟩
    exact ⟨fun index =>
      (circuit.gateClauses_correct index input values).mpr
        (hconsistent index), houtput⟩

/-- Satisfying assignments of the explicitly listed CNF clauses. -/
abbrev CNFModels (circuit : SequentialBooleanCircuit inputs gates) :=
  {assignment : CircuitVariable inputs gates → Bool //
    CNFHolds assignment circuit.cnf}

/-- Splitting the input and auxiliary variables identifies CNF models
with accepting consistent circuit extensions. -/
def acceptingExtensionEquivCNF
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.AcceptingExtensions ≃ circuit.CNFModels where
  toFun := fun extension =>
    ⟨Sum.elim extension.1.1 extension.1.2,
      (circuit.cnf_correct extension.1.1 extension.1.2).2 extension.2⟩
  invFun := fun model =>
    ⟨((fun index => model.1 (Sum.inl index)),
        (fun index => model.1 (Sum.inr index))), by
      have hfun :
          Sum.elim (fun index => model.1 (Sum.inl index))
            (fun index => model.1 (Sum.inr index)) = model.1 := by
        funext wire
        cases wire <;> rfl
      apply (circuit.cnf_correct _ _).1
      simpa only [hfun] using model.2⟩
  left_inv := by
    rintro ⟨⟨input, values⟩, h⟩
    apply Subtype.ext
    apply Prod.ext <;> funext index <;> rfl
  right_inv := by
    intro model
    apply Subtype.ext
    funext wire
    cases wire <;> rfl

/-- The explicit width-three CNF has exactly the same number of
accepting assignments as the circuit's external input problem. -/
theorem card_acceptingInputs_eq_cnfModels
    (circuit : SequentialBooleanCircuit inputs gates) :
    Fintype.card circuit.AcceptingInputs =
      Fintype.card circuit.CNFModels := by
  classical
  exact (Fintype.card_congr circuit.acceptingInputEquivExtension).trans
    (Fintype.card_congr circuit.acceptingExtensionEquivCNF)

/-- Evaluate the CNF using one ordinary fixed-length Boolean witness
word: input bits first, auxiliary gate bits second. -/
def CNFFinHolds (circuit : SequentialBooleanCircuit inputs gates)
    (bits : Fin (inputs + gates) → Bool) : Prop :=
  CNFHolds (bits ∘ finSumFinEquiv) circuit.cnf

/-- The standard `Fin (inputs + gates)` witness format is equivalent
to the explicitly split input/gate variable format. -/
def cnfModelsEquivFinWords
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.CNFModels ≃
      {bits : Fin (inputs + gates) → Bool // circuit.CNFFinHolds bits} where
  toFun := fun model =>
    ⟨model.1 ∘ finSumFinEquiv.symm, by
      change CNFHolds
        ((model.1 ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv)
        circuit.cnf
      simpa [Function.comp_assoc] using model.2⟩
  invFun := fun bits =>
    ⟨bits.1 ∘ finSumFinEquiv, bits.2⟩
  left_inv := by
    intro model
    apply Subtype.ext
    funext wire
    simp
  right_inv := by
    intro bits
    apply Subtype.ext
    funext index
    simp

/-- Exact fixed-length witness count for the parsimonious CNF. -/
theorem card_acceptingInputs_eq_cnfFinSum
    (circuit : SequentialBooleanCircuit inputs gates) :
    Fintype.card circuit.AcceptingInputs =
      ∑ bits : Fin (inputs + gates) → Bool,
        if circuit.CNFFinHolds bits then 1 else 0 := by
  classical
  calc
    _ = Fintype.card circuit.CNFModels :=
      circuit.card_acceptingInputs_eq_cnfModels
    _ = Fintype.card
        {bits : Fin (inputs + gates) → Bool //
          circuit.CNFFinHolds bits} :=
      Fintype.card_congr circuit.cnfModelsEquivFinWords
    _ = _ := by
      rw [Fintype.card_subtype]
      simp only [Finset.sum_boole, Nat.cast_id]

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
