module

public import Undec.Network.FourierSelector
public import Undec.Network.Reflection.Letters
public import Undec.Network.EqualitySelectorHard

/-! The selector for two disjoint sets of values, with no restriction on values outside them. -/

@[expose] public section

namespace Undec.Network.BlockSelector

open Undec.Fourier (selectorPorts)
open scoped BigOperators

variable {q : ℕ}

/-- The payload slots are unrestricted. The selecting slots use the two designated sets. -/
def allowed (first second : Finset (Fin q)) (nested : Bool) (j : Fin 4) : Finset (Fin q) :=
  if j = 2 then if nested then first else second
  else if j = 3 then if nested then second else first
  else Finset.univ

def restrictedPair (K : Type) [Semiring K] (values : Finset (Fin q)) (x y : Fin q) : K :=
  if x = y ∧ x ∈ values then 1 else 0

/-- The product of the four restricted or unrestricted pairings in one smoothing. -/
def smoothing (K : Type) [CommSemiring K] (first second : Finset (Fin q)) (nested : Bool)
    (x : Fin 8 → Fin q) : K :=
  ∏ j, restrictedPair K (allowed first second nested j) (x (selectorPorts nested (j, 0))) (x (selectorPorts nested (j, 1)))

/-- An eight-port selector, with the two selecting pairs last in cyclic order. -/
def selector (K : Type) [CommSemiring K] (first second : Finset (Fin q)) : Signature K q :=
  ⟨8, fun x => smoothing K first second true x + smoothing K first second false x⟩

private theorem smoothing_eq_indicator (K : Type) [CommSemiring K] (first second : Finset (Fin q))
    (nested : Bool) (x : Fin 8 → Fin q) :
    smoothing K first second nested x = if ∀ j : Fin 4,
      x (selectorPorts nested (j, 0)) = x (selectorPorts nested (j, 1)) ∧
      x (selectorPorts nested (j, 0)) ∈ allowed first second nested j then 1 else 0 := by
  classical
  simp only [smoothing, restrictedPair, Fintype.prod_boole]
  split_ifs <;> simp_all

/-- Disjoint selecting sets make the two smoothing terms mutually exclusive. -/
theorem selector_entries (K : Type) [CommSemiring K] (first second : Finset (Fin q))
    (disjoint : Disjoint first second) (x : Fin 8 → Fin q) :
    (selector K first second).table x = 0 ∨ (selector K first second).table x = 1 := by
  classical
  change smoothing K first second true x + smoothing K first second false x = 0 ∨ _
  simp only [selector, smoothing_eq_indicator]
  split_ifs with h₁ h₂
  · have a := (h₁ 2).2
    have b := (h₂ 2).2
    have ia : selectorPorts true (2, 0) = 4 := by decide
    have ib : selectorPorts false (2, 0) = 4 := by decide
    simp only [ia, allowed, eq_self, ite_true] at a
    simp only [ib, allowed, eq_self, ite_true, Bool.false_eq_true, ite_false] at b
    exact (Finset.disjoint_left.mp disjoint a b).elim
  · simp
  · simp
  · simp

private theorem restrictedPair_eval (values : Finset (Fin q)) (l r : Fin q → Qbar) :
    (∑ x : Fin 2 → Fin q, restrictedPair Qbar values (x 0) (x 1) * (l (x 0) * r (x 1))) =
      ∑ y ∈ values, l y * r y := by
  classical
  let e := (finTwoArrowEquiv (Fin q)).symm
  calc
    _ = ∑ x : Fin q × Fin q, restrictedPair Qbar values x.1 x.2 * (l x.1 * r x.2) :=
      (Equiv.sum_comp e _).symm
    _ = ∑ a : Fin q, if a ∈ values then l a * r a else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [restrictedPair, ite_mul]
      · intro b _ h
        simp [restrictedPair, Ne.symm h]
      · simp
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem smoothing_contraction (first second : Finset (Fin q)) (nested : Bool)
    (letters : Fin 8 → Fin q → Qbar) :
    (∑ x : Fin 8 → Fin q, smoothing Qbar first second nested x * ∏ i, letters i (x i)) =
      ∏ j : Fin 4, ∑ y ∈ allowed first second nested j,
        letters (selectorPorts nested (j, 0)) y * letters (selectorPorts nested (j, 1)) y := by
  let e := selectorPorts nested
  let each (j : Fin 4) (x : Fin 2 → Fin q) := restrictedPair Qbar (allowed first second nested j) (x 0) (x 1) *
    (letters (e (j, 0)) (x 0) * letters (e (j, 1)) (x 1))
  let reindex : (Fin 4 → Fin 2 → Fin q) ≃ (Fin 8 → Fin q) :=
    { toFun := fun x i => x (e.symm i).1 (e.symm i).2
      invFun := fun x j k => x (e (j, k))
      left_inv := by intro x; funext j k; simp
      right_inv := by intro x; funext i; simp }
  calc
    _ = ∑ x : Fin 4 → Fin 2 → Fin q,
        smoothing Qbar first second nested (reindex x) * ∏ i, letters i (reindex x i) :=
      (Equiv.sum_comp reindex _).symm
    _ = ∑ x : Fin 4 → Fin 2 → Fin q, ∏ j, each j (x j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold smoothing
      rw [← Equiv.prod_comp e (fun i => letters i (reindex x i)), Fintype.prod_prod_type,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      change restrictedPair Qbar (allowed first second nested j)
        (reindex x (e (j, 0))) (reindex x (e (j, 1))) *
        (∏ k : Fin 2, letters (e (j, k)) (reindex x (e (j, k)))) = each j (x j)
      simp only [Fin.prod_univ_two, each, reindex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    _ = ∏ j : Fin 4, ∑ x, each j x := (Fintype.prod_sum each).symm
    _ = _ := Finset.prod_congr rfl fun j _ => restrictedPair_eval _ _ _

/-- Evaluation on eight letters is the sum of the two corresponding products of binary evaluations. -/
theorem selector_onLetters (first second : Finset (Fin q)) (letters : Fin 8 → Fin q → Qbar) :
    (selector Qbar first second).onLetters letters =
      (∏ j : Fin 4, ∑ y ∈ allowed first second true j,
        letters (selectorPorts true (j, 0)) y * letters (selectorPorts true (j, 1)) y) +
      ∏ j : Fin 4, ∑ y ∈ allowed first second false j,
        letters (selectorPorts false (j, 0)) y * letters (selectorPorts false (j, 1)) y := by
  change (∑ x : Fin 8 → Fin q,
    (smoothing Qbar first second true x + smoothing Qbar first second false x) * ∏ i, letters i (x i)) = _
  simp_rw [add_mul, Finset.sum_add_distrib, smoothing_contraction]

private def selected (K : Type) [Semiring K] (values : Finset (Fin q)) (x : Fin q) : K :=
  if x ∈ values then 1 else 0

private def payloadTerm (K : Type) [Semiring K] (nested : Bool) (a : Fin 4 → Fin q) : K :=
  if nested then (if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0)
  else (if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0)

private theorem selector_joined_table (K : Type) [CommSemiring K] (first second : Finset (Fin q))
    (a : Fin 4 → Fin q) (x y : Fin q) :
    (selector K first second).table (Fin.append a ![x, x, y, y]) =
      payloadTerm K true a * selected K first x * selected K second y +
      payloadTerm K false a * selected K second x * selected K first y := by
  have appended : Fin.append a ![x, x, y, y] = ![a 0, a 1, a 2, a 3, x, x, y, y] := by
    funext i
    fin_cases i <;> rfl
  rw [appended]
  simp [selector, smoothing, Fin.prod_univ_four, restrictedPair, allowed, payloadTerm, selected]

private theorem sum_selected (K : Type) [Semiring K] (values : Finset (Fin q)) :
    (∑ x, selected K values x) = (values.card : K) := by
  classical
  unfold selected
  rw [← Finset.sum_filter]
  simp

/-- Tying both selecting pairs returns the loop with the product of the two set sizes. -/
theorem selector_joined_pairs (K : Type) [CommSemiring K] (first second : Finset (Fin q))
    (a : Fin 4 → Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, (selector K first second).table (Fin.append a ![x, x, y, y])) =
      (first.card : K) * (second.card : K) * (EqualitySelectorClosure.payload K q).table a := by
  simp_rw [selector_joined_table, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_selected]
  change payloadTerm K true a * (first.card : K) * second.card +
    payloadTerm K false a * second.card * first.card =
    (first.card : K) * second.card * (payloadTerm K false a + payloadTerm K true a)
  ring

end Undec.Network.BlockSelector
