module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Finite sums over independent groups of ports. -/

public section

namespace Undec

open scoped BigOperators

/-- If each edge occurs at exactly one port, the sum over edge states of a product of
vertex and port factors splits into a product of sums over the vertices. -/
theorem sum_weight_mul_portProduct {ι E A R : Type*} {κ : ι → Type*}
    [Fintype ι] [Fintype E] [Fintype A] [∀ i, Fintype (κ i)]
    [DecidableEq ι] [DecidableEq E] [∀ i, DecidableEq (κ i)] [CommSemiring R]
    (port : (Σ i, κ i) ≃ E) (weight : ∀ i, (κ i → A) → R) (factor : E → A → R) :
    (∑ state : E → A,
      (∏ i, weight i (fun j => state (port ⟨i, j⟩))) * ∏ e, factor e (state e)) =
      ∏ i, ∑ localState : κ i → A,
        weight i localState * ∏ j, factor (port ⟨i, j⟩) (localState j) := by
  classical
  let assignments : (E → A) ≃ (∀ i, κ i → A) :=
    (Equiv.arrowCongr port.symm (Equiv.refl A)).trans (Equiv.piCurry (fun _ _ => A))
  calc
    _ = ∑ state : ∀ i, κ i → A, (∏ i, weight i (state i)) *
          ∏ i, ∏ j, factor (port ⟨i, j⟩) (state i j) := by
      apply Fintype.sum_equiv assignments
      intro state
      congr 1
      rw [← Fintype.prod_sigma' (fun i j => factor (port ⟨i, j⟩) (assignments state i j))]
      exact Fintype.prod_equiv port.symm _ _ fun e => by
        change factor e (state e) = factor (port (port.symm e)) (state (port (port.symm e)))
        rw [Equiv.apply_symm_apply]
    _ = ∑ state : ∀ i, κ i → A, ∏ i, weight i (state i) *
          ∏ j, factor (port ⟨i, j⟩) (state i j) := by
      simp only [Finset.prod_mul_distrib]
    _ = _ := (Fintype.prod_sum (fun (i : ι) (localState : κ i → A) =>
      weight i localState * ∏ j, factor (port ⟨i, j⟩) (localState j))).symm

end Undec
