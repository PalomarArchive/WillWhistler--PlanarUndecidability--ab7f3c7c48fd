module

public import Undec.Core.Holant.Problem.PottsIncidenceHolant

/-!
# Fusing trivalent equality vertices

Two three-port equality signatures joined by one summed internal spin
give a four-port equality signature. This is the local algebraic move
behind reducing unbounded graph-vertex degrees. A bipartite gadget
needs a right identity strand between the two left equality nodes;
that contraction is proved in `PottsBipartiteEqualityChain`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open scoped Classical BigOperators

theorem isUniform_three_iff (a b c : Fin 3) :
    IsUniform ![a, b, c] ↔ a = b ∧ b = c := by
  constructor
  · intro h
    exact ⟨h 0 1, h 1 2⟩
  · rintro ⟨rfl, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

theorem isUniform_four_iff (a b c d : Fin 3) :
    IsUniform ![a, b, c, d] ↔ a = b ∧ b = c ∧ c = d := by
  constructor
  · intro h
    exact ⟨h 0 1, h 1 2, h 2 3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Summing the internal spin of two joined trivalent equality nodes
produces an equality node with their four remaining ports. -/
theorem cubicEquality_fusion {K : Type} [CommSemiring K]
    (a b c d : Fin 3) :
    (∑ middle : Fin 3,
      (equalitySignature (K := K) 3).table ![a, b, middle] *
        (equalitySignature (K := K) 3).table ![middle, c, d]) =
      (equalitySignature (K := K) 4).table ![a, b, c, d] := by
  simp only [equalitySignature, isUniform_three_iff,
    isUniform_four_iff]
  by_cases hab : a = b
  · by_cases hcd : c = d
    · subst b
      subst d
      simp
    · simp [hab, hcd]
  · simp [hab]

/-- A nonempty equality node forces every remaining port to carry
the colour at its first port. -/
theorem isUniform_cons_iff {n : ℕ}
    (first : Fin 3) (rest : Fin n → Fin 3) :
    IsUniform (Fin.cons first rest) ↔
      ∀ port : Fin n, rest port = first := by
  constructor
  · intro h port
    exact h port.succ 0
  · intro h left right
    have hfirst (port : Fin (n + 1)) :
        (Fin.cons first rest : Fin (n + 1) → Fin 3) port = first := by
      refine Fin.cases ?_ ?_ port
      · rfl
      · intro i
        exact h i
    exact (hfirst left).trans (hfirst right).symm

theorem isUniform_cons_cons_iff {n : ℕ}
    (first second : Fin 3) (rest : Fin n → Fin 3) :
    IsUniform (Fin.cons first (Fin.cons second rest)) ↔
      second = first ∧ ∀ port : Fin n, rest port = first := by
  rw [isUniform_cons_iff]
  constructor
  · intro h
    exact ⟨h 0, fun port => h port.succ⟩
  · rintro ⟨hsecond, hrest⟩
    intro port
    refine Fin.cases ?_ ?_ port
    · exact hsecond
    · intro i
      exact hrest i

/-- Joining a three-port equality node to an equality node of any
arity and summing the internal spin yields the larger equality node.
This is the induction step for a tree of fixed trivalent nodes. -/
theorem cubicEquality_fusion_general {K : Type} [CommSemiring K]
    {n : ℕ} (first second : Fin 3) (rest : Fin n → Fin 3) :
    (∑ middle : Fin 3,
      (equalitySignature (K := K) 3).table
          ![first, second, middle] *
        (equalitySignature (K := K) (n + 1)).table
          (Fin.cons middle rest)) =
      (equalitySignature (K := K) (n + 2)).table
        (Fin.cons first (Fin.cons second rest)) := by
  simp only [equalitySignature]
  rw [isUniform_cons_cons_iff]
  simp only [isUniform_three_iff, isUniform_cons_iff]
  by_cases hfirst : first = second
  · subst second
    simp only [eq_self, true_and, ite_mul, one_mul, zero_mul]
    simp [eq_comm]
  · have hreverse : second ≠ first := Ne.symm hfirst
    simp [hfirst, hreverse]

/-- A path of trivalent equality nodes terminated by one unary
equality node. Its boundary has `n + 1` ports and it uses exactly
`n` trivalent nodes. -/
noncomputable def cubicEqualityChain {K : Type} [CommSemiring K] :
    (n : ℕ) → (Fin (n + 1) → Fin 3) → K
  | 0, colours =>
      (equalitySignature (K := K) 1).table colours
  | n + 1, colours =>
      ∑ middle : Fin 3,
        (equalitySignature (K := K) 3).table
            ![colours 0, colours 1, middle] *
          cubicEqualityChain n
            (Fin.cons middle (fun i : Fin n => colours i.succ.succ))

/-- The fixed two-signature palette `{EQ₁, EQ₃}` realizes equality
at every positive arity through a linear-size path of trivalent nodes.
This is the exact tensor identity before code-level construction. -/
theorem cubicEqualityChain_eq {K : Type} [CommSemiring K]
    (n : ℕ) (colours : Fin (n + 1) → Fin 3) :
    cubicEqualityChain (K := K) n colours =
      (equalitySignature (K := K) (n + 1)).table colours := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [cubicEqualityChain, ih]
      have hsplit :
          Fin.cons (colours 0)
              (Fin.cons (colours 1)
                (fun i : Fin n => colours i.succ.succ)) =
            colours := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro k
            rfl
      rw [← hsplit]
      exact cubicEquality_fusion_general
        (colours 0) (colours 1)
        (fun i : Fin n => colours i.succ.succ)

end Undec.Core.Holant.Problem.Potts
