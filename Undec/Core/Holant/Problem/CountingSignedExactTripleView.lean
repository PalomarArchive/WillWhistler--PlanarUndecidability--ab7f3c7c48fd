module

public import Undec.Core.Holant.Problem.CountingExactThreeCNF

/-!
# Typed triples for exact-width signed CNF clauses

The public exact-three-CNF source stores each clause as a list with a
proof of length three. A positive one-in-three compiler needs to read
its three signed occurrences by position. This view retains the
original variable set and count, including repeated literals.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- A signed clause is three ordered occurrences, which may repeat
both variables and polarities. -/
abbrev SignedTriple (n : ℕ) :=
  (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)

structure SignedTripleCNF where
  varCount : ℕ
  clauses : List (SignedTriple varCount)

namespace SignedTripleCNF

def Satisfies (formula : SignedTripleCNF)
    (bits : Fin formula.varCount → Bool) : Prop :=
  ∀ clause ∈ formula.clauses,
    bits clause.1.1 = clause.1.2 ∨
      bits clause.2.1.1 = clause.2.1.2 ∨
        bits clause.2.2.1 = clause.2.2.2

instance (formula : SignedTripleCNF)
    (bits : Fin formula.varCount → Bool) :
    Decidable (formula.Satisfies bits) := by
  unfold Satisfies
  infer_instance

def count (formula : SignedTripleCNF) : ℕ :=
  ∑ bits : Fin formula.varCount → Bool,
    if formula.Satisfies bits then 1 else 0

end SignedTripleCNF

namespace ThreeCNF.ExactThreeCNF

/-- The three literal occurrences at one numbered exact-width
source clause. -/
def clauseTriple (formula : ThreeCNF.ExactThreeCNF)
    (index : Fin formula.formula.clauses.length) :
    SignedTriple formula.formula.varCount := by
  let clause := formula.formula.clauses.get index
  have hlength : clause.length = 3 :=
    formula.exactWidth clause
      (List.get_mem formula.formula.clauses index)
  exact (clause.get ⟨0, by omega⟩,
    clause.get ⟨1, by omega⟩,
    clause.get ⟨2, by omega⟩)

/-- The exact-width source formula as a list of ordered signed
triples on the identical variable set. -/
def signedTripleView
    (formula : ThreeCNF.ExactThreeCNF) : SignedTripleCNF where
  varCount := formula.formula.varCount
  clauses := List.ofFn formula.clauseTriple

theorem clauseTriple_eq_list
    (formula : ThreeCNF.ExactThreeCNF)
    (index : Fin formula.formula.clauses.length) :
    formula.formula.clauses.get index =
      [(formula.clauseTriple index).1,
        (formula.clauseTriple index).2.1,
        (formula.clauseTriple index).2.2] := by
  have hlength := formula.exactWidth
    (formula.formula.clauses.get index)
    (List.get_mem formula.formula.clauses index)
  obtain ⟨first, second, third, hclause⟩ :=
    List.length_eq_three.mp hlength
  simp only [clauseTriple]
  have hclause' : formula.formula.clauses[index.val] =
      [first, second, third] := hclause
  have hfirst : (formula.formula.clauses.get index).get
      ⟨0, by omega⟩ = first := by
    simp [hclause']
  have hsecond : (formula.formula.clauses.get index).get
      ⟨1, by omega⟩ = second := by
    simp [hclause']
  have hthird : (formula.formula.clauses.get index).get
      ⟨2, by omega⟩ = third := by
    simp [hclause']
  exact hclause.trans (by rw [hfirst, hsecond, hthird])

theorem signedTripleView_satisfies_iff
    (formula : ThreeCNF.ExactThreeCNF)
    (bits : Fin formula.formula.varCount → Bool) :
    formula.signedTripleView.Satisfies bits ↔
      formula.formula.Satisfies bits := by
  simp only [SignedTripleCNF.Satisfies,
    signedTripleView, ThreeCNF.Satisfies]
  constructor
  · intro h clause hmember
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hmember
    have htriple := h (formula.clauseTriple index)
      (List.mem_ofFn.mpr ⟨index, rfl⟩)
    rw [formula.clauseTriple_eq_list index]
    rcases htriple with hfirst | hsecond | hthird
    · exact ⟨_, by simp, hfirst⟩
    · exact ⟨_, by simp, hsecond⟩
    · exact ⟨_, by simp, hthird⟩
  · intro h triple hmember
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmember
    have hclause := h (formula.formula.clauses.get index)
      (List.get_mem formula.formula.clauses index)
    rw [formula.clauseTriple_eq_list index] at hclause
    obtain ⟨literal, hliteral, hvalue⟩ := hclause
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hliteral
    rcases hliteral with hfirst | hsecond | hthird
    · exact Or.inl (hfirst ▸ hvalue)
    · exact Or.inr (Or.inl (hsecond ▸ hvalue))
    · exact Or.inr (Or.inr (hthird ▸ hvalue))

set_option maxHeartbeats 1000000 in
/-- Reading exact-width clauses as typed triples is parsimonious. -/
theorem signedTripleView_count
    (formula : ThreeCNF.ExactThreeCNF) :
    formula.signedTripleView.count = formula.count := by
  classical
  unfold SignedTripleCNF.count ThreeCNF.ExactThreeCNF.count ThreeCNF.count
  apply Finset.sum_congr rfl
  intro bits _
  change Fin formula.formula.varCount → Bool at bits
  by_cases h : formula.formula.Satisfies bits
  · have hview := (formula.signedTripleView_satisfies_iff bits).mpr h
    simp [h, hview]
  · have hview : ¬ formula.signedTripleView.Satisfies bits :=
      fun hv => h ((formula.signedTripleView_satisfies_iff bits).mp hv)
    simp [h, hview]

end ThreeCNF.ExactThreeCNF

end Undec.Core.Holant.Problem
