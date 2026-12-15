module

public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Mathlib.Tactic

/-!
# Vanishing of a flow term at a bridge edge

The inclusion-exclusion definition of the unscaled flow coefficient
has an exact cancellation whenever one named edge raises graphic rank
in every selected subset of the remaining edges. This is the algebraic
bridge-vanishing step used in the radial coefficient argument.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {E : Type*} [DecidableEq E]

private theorem powerset_sum_insert_split
    (s : Finset E) (edge : E) (hedge : edge ∉ s)
    (f : Finset E → ℤ) :
    (∑ a ∈ (insert edge s).powerset, f a) =
      (∑ a ∈ s.powerset, f a) +
        ∑ a ∈ s.powerset, f (insert edge a) := by
  rw [Finset.powerset_insert]
  have hdisjoint : Disjoint s.powerset
      (s.powerset.image (insert edge)) := by
    apply Finset.disjoint_left.mpr
    intro a ha himage
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp himage
    have hno : edge ∉ insert edge b :=
      Finset.notMem_of_mem_powerset_of_notMem ha hedge
    exact hno (Finset.mem_insert_self edge b)
  rw [Finset.sum_union hdisjoint]
  congr 1
  rw [Finset.sum_image]
  intro a ha b hb hab
  have haedge : edge ∉ a :=
    Finset.notMem_of_mem_powerset_of_notMem ha hedge
  have hbedge : edge ∉ b :=
    Finset.notMem_of_mem_powerset_of_notMem hb hedge
  have := congrArg (fun t : Finset E => t.erase edge) hab
  simpa [haedge, hbedge] using this

/-- An edge that raises rank in every subset of the remaining selected
edges has zero flow coefficient, for every integer spin count. -/
theorem flowSupportCoefficient_eq_zero_of_bridge
    (q : ℤ) (rank : Finset E → ℕ)
    (selected : Finset E) (edge : E)
    (hedge : edge ∈ selected)
    (hbridge : ∀ a ⊆ selected.erase edge,
      rank (insert edge a) = rank a + 1) :
    flowSupportCoefficient q rank selected = 0 := by
  let s := selected.erase edge
  have hno : edge ∉ s := by simp [s]
  have hselected : insert edge s = selected :=
    Finset.insert_erase hedge
  unfold flowSupportCoefficient
  rw [← hselected, powerset_sum_insert_split s edge hno]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a ha
  have has : a ⊆ s := Finset.mem_powerset.mp ha
  have haedge : edge ∉ a :=
    Finset.notMem_of_mem_powerset_of_notMem ha hno
  have hcardA : (insert edge a).card = a.card + 1 :=
    Finset.card_insert_of_notMem haedge
  have hcardS : (insert edge s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hno
  have hcardLe : a.card ≤ s.card := Finset.card_le_card has
  have hsign : (insert edge s).card - a.card =
      ((insert edge s).card - (insert edge a).card) + 1 := by
    omega
  have hexp : (insert edge a).card - rank (insert edge a) =
      a.card - rank a := by
    rw [hcardA, hbridge a has]
    omega
  rw [hsign, hexp, pow_succ]
  ring

omit [DecidableEq E] in
/-- Coefficient extraction selects exactly the subsets with the
specified number of named edge occurrences. -/
theorem flowSupportPolynomial_coeff_eq_sum_card
    (q : ℤ) (rank : Finset E → ℕ)
    (edges : Finset E) (degree : ℕ) :
    (flowSupportPolynomial q edges rank).coeff degree =
      ∑ selected ∈ edges.powerset,
        if selected.card = degree then
          flowSupportCoefficient q rank selected else 0 := by
  classical
  unfold flowSupportPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro selected _
  by_cases h : selected.card = degree
  · simp only [ite_eq_left h, ite_eq_left h.symm]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- A flow-support polynomial has no coefficient beyond its number
of named edge occurrences. -/
theorem flowSupportPolynomial_coeff_eq_zero_of_card_lt
    (q : ℤ) (rank : Finset E → ℕ)
    (edges : Finset E) (degree : ℕ)
    (hdegree : edges.card < degree) :
    (flowSupportPolynomial q edges rank).coeff degree = 0 := by
  classical
  rw [flowSupportPolynomial_coeff_eq_sum_card]
  apply Finset.sum_eq_zero
  intro selected hselected
  have hcard : selected.card ≤ edges.card :=
    Finset.card_le_card (Finset.mem_powerset.mp hselected)
  have hne : selected.card ≠ degree :=
    Nat.ne_of_lt (lt_of_le_of_lt hcard hdegree)
  simp only [ite_eq_right hne]

/-- If every nonessential subset at the selected degree has a bridge,
only essential subsets contribute to that flow coefficient. The
caller supplies the geometric classification of essential subsets. -/
theorem flowSupportPolynomial_coeff_eq_essential_sum
    (q : ℤ) (rank : Finset E → ℕ)
    (edges : Finset E) (degree : ℕ)
    (essential : Finset E → Prop)
    (hbridge : ∀ selected ∈ edges.powerset,
      selected.card = degree → ¬ essential selected →
        ∃ edge ∈ selected,
          ∀ a ⊆ selected.erase edge,
            rank (insert edge a) = rank a + 1) :
    (flowSupportPolynomial q edges rank).coeff degree =
      ∑ selected ∈ edges.powerset.filter
        (fun selected => selected.card = degree ∧ essential selected),
          flowSupportCoefficient q rank selected := by
  classical
  rw [flowSupportPolynomial_coeff_eq_sum_card,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro selected hselected
  by_cases hcard : selected.card = degree
  · by_cases hessential : essential selected
    · simp [hcard, hessential]
    · obtain ⟨edge, hedge, hrank⟩ :=
        hbridge selected hselected hcard hessential
      have hzero := flowSupportCoefficient_eq_zero_of_bridge
        q rank selected edge hedge hrank
      simp [hcard, hessential, hzero]
  · simp [hcard]

end Undec.Core.Holant.Problem
