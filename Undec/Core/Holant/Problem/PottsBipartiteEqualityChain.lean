module

public import Undec.Core.Holant.Problem.PottsEqualityFusion

/-!
# Equality chains in a fixed bipartite Potts palette

Left equality vertices cannot be adjacent in a bipartite Holant code.
A right binary equality vertex transmits the internal colour between
each pair of left vertices. This file proves that the resulting
alternating path realizes equality at every positive arity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open scoped Classical BigOperators

/-- A genuinely fixed bipartite palette. The left side has unary and
trivalent equality; the right side has the Potts interaction and a
binary identity strand. -/
noncomputable def fixedPalette {K : Type} [CommSemiring K]
    (weight : K) : Palette K 3 where
  left := [equalitySignature 1, equalitySignature 3]
  right := [interactionSignature weight, equalitySignature 2]

theorem isUniform_two_iff (first second : Fin 3) :
    IsUniform ![first, second] ↔ first = second := by
  constructor
  · intro h
    exact h 0 1
  · rintro rfl
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

/-- A right binary equality vertex passes its input colour across
the two incidence edges without changing a downstream tensor. -/
theorem binaryEquality_contract {K : Type} [CommSemiring K]
    (first : Fin 3) (value : Fin 3 → K) :
    (∑ second : Fin 3,
      (equalitySignature (K := K) 2).table ![first, second] *
        value second) = value first := by
  simp only [equalitySignature, isUniform_two_iff]
  simp

/-- A left trivalent equality node joined through one right identity
strand to a larger left equality tensor yields the larger tensor. -/
theorem bipartiteCubicEquality_fusion
    {K : Type} [CommSemiring K]
    {n : ℕ} (first second : Fin 3) (rest : Fin n → Fin 3) :
    (∑ bridgeLeft : Fin 3,
      ∑ bridgeRight : Fin 3,
        (equalitySignature (K := K) 3).table
            ![first, second, bridgeLeft] *
          (equalitySignature (K := K) 2).table
            ![bridgeLeft, bridgeRight] *
          (equalitySignature (K := K) (n + 1)).table
            (Fin.cons bridgeRight rest)) =
      (equalitySignature (K := K) (n + 2)).table
        (Fin.cons first (Fin.cons second rest)) := by
  calc
    _ = ∑ bridgeLeft : Fin 3,
          (equalitySignature (K := K) 3).table
              ![first, second, bridgeLeft] *
            (∑ bridgeRight : Fin 3,
              (equalitySignature (K := K) 2).table
                  ![bridgeLeft, bridgeRight] *
                (equalitySignature (K := K) (n + 1)).table
                  (Fin.cons bridgeRight rest)) := by
      apply Finset.sum_congr rfl
      intro bridgeLeft _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro bridgeRight _
      ring
    _ = ∑ bridgeLeft : Fin 3,
          (equalitySignature (K := K) 3).table
              ![first, second, bridgeLeft] *
            (equalitySignature (K := K) (n + 1)).table
              (Fin.cons bridgeLeft rest) := by
      apply Finset.sum_congr rfl
      intro bridgeLeft _
      rw [binaryEquality_contract]
    _ = _ := cubicEquality_fusion_general first second rest

/-- Tensor contraction along an alternating path: `n` trivalent left
nodes, `n` right identity nodes, and one terminal unary left node. -/
noncomputable def bipartiteCubicEqualityChain
    {K : Type} [CommSemiring K] :
    (n : ℕ) → (Fin (n + 1) → Fin 3) → K
  | 0, colours =>
      (equalitySignature (K := K) 1).table colours
  | n + 1, colours =>
      ∑ bridgeLeft : Fin 3,
        ∑ bridgeRight : Fin 3,
          (equalitySignature (K := K) 3).table
              ![colours 0, colours 1, bridgeLeft] *
            (equalitySignature (K := K) 2).table
              ![bridgeLeft, bridgeRight] *
            bipartiteCubicEqualityChain n
              (Fin.cons bridgeRight
                (fun i : Fin n => colours i.succ.succ))

/-- The alternating contraction of signatures from `fixedPalette`
equals positive-arity equality with no scalar correction. Constructing
its certified planar gadget code is a separate obligation. -/
theorem bipartiteCubicEqualityChain_eq
    {K : Type} [CommSemiring K]
    (n : ℕ) (colours : Fin (n + 1) → Fin 3) :
    bipartiteCubicEqualityChain (K := K) n colours =
      (equalitySignature (K := K) (n + 1)).table colours := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bipartiteCubicEqualityChain, ih]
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
      exact bipartiteCubicEquality_fusion
        (colours 0) (colours 1)
        (fun i : Fin n => colours i.succ.succ)

end Undec.Core.Holant.Problem.Potts
