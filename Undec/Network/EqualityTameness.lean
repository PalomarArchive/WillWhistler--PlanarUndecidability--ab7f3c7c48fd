module

public import Undec.Network.Tameness

/-! Tameness of equalities from a finite library of pointwise letter products. -/

@[expose] public section

namespace Undec.Lettering

open scoped BigOperators

/-- Pointwise letter products in a finite family up to scale give tame equality factors. -/
theorem tame_of_finite_equality_products_up_to_scalar {q : ℕ} {Γ ι : Type} [Finite ι]
    (L : Lettering q Γ) (factors : ι → Fin q → Qbar)
    (covers : ∀ word : List (Fin q), ∃ t : ι, ∃ scalar : Qbar, ∀ x,
      (word.map fun a => L.letter a x).prod = scalar * factors t x)
    (p : Palette Qbar q) (right : p.right = []) (equalities : p.equalities = true) : L.Tame p := by
  classical
  by_cases empty : q = 0
  · subst q
    intro k
    refine ⟨{0}, Set.finite_singleton 0, ?_⟩
    intro edgeCount row valid ports present distinct
    obtain ⟨_, j, _⟩ := present
    refine ⟨0, Set.mem_singleton 0, 1, fun state => ?_⟩
    exact (state j).elim0
  let : NeZero q := ⟨empty⟩
  intro k
  let form (data : ι × Finset (Fin k)) (state : Fin k → Fin q) :=
    ∑ x : Fin q, factors data.1 x * ∏ j ∈ data.2, L.letter (state j) x
  refine ⟨Set.range form, Set.finite_range form, ?_⟩
  intro edgeCount row valid ports present distinct
  have onlyEquality : p.equalities = true ∧ row.label = p.right.length ∧ row.ports ≠ [] := by
    rcases valid with listed | equal
    · simp [Row.Valid, right] at listed
    · exact equal
  have positive : 0 < row.ports.length := List.length_pos_iff.mpr onlyEquality.2.2
  obtain ⟨_, fallback, _⟩ := present
  let isPinned (i : Fin row.ports.length) : Prop := ∃ a, ports i = .inl a
  let pinned := Finset.univ.filter isPinned
  let unbound := Finset.univ.filter (fun i => ¬ isPinned i)
  let pin (i : Fin row.ports.length) : Fin q := (ports i).elim id (fun _ => 0)
  let free (i : Fin row.ports.length) : Fin k := (ports i).elim (fun _ => fallback) id
  have freePort (i : Fin row.ports.length) (hi : i ∈ unbound) : ports i = .inr (free i) := by
    have hp := (Finset.mem_filter.mp hi).2
    cases he : ports i with
    | inl a => exact (hp ⟨a, he⟩).elim
    | inr j => simp [free, he]
  have free_injective : Set.InjOn free (↑unbound : Set (Fin row.ports.length)) := by
    intro i hi j hj same
    exact distinct i j (free j) ((freePort i hi).trans (congrArg Sum.inr same)) (freePort j hj)
  obtain ⟨pattern, scalar, pattern_value⟩ := covers (pinned.toList.map pin)
  refine ⟨form (pattern, unbound.image free), Set.mem_range_self _, scalar, ?_⟩
  intro state
  let value (x : Fin q) (i : Fin row.ports.length) := L.letter ((ports i).elim id state) x
  have evaluate : L.partialFactor (row.structuralTensor p) ports state = ∑ x, ∏ i, value x i := by
    have labels : p.equalities = true ∧ row.label = p.right.length := ⟨equalities, onlyEquality.2.1⟩
    calc
      _ = (equality Qbar q row.ports.length).onLetters (fun i x => value x i) := by
        simp only [Lettering.partialFactor, Signature.onLetters, Row.structuralTensor, ite_eq_left labels, value]
        rfl
      _ = _ := Lettering.equality_onLetters positive _
  rw [evaluate]
  change (∑ x, ∏ i, value x i) = scalar * ∑ x, factors pattern x * ∏ j ∈ unbound.image free, L.letter (state j) x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpin : scalar * factors pattern x = ∏ i ∈ pinned, value x i := by
    rw [← pattern_value]
    calc
      _ = ∏ i ∈ pinned, L.letter (pin i) x := by
        simpa only [List.map_map, Finset.toList_toFinset, Function.comp_def] using
          (List.prod_toFinset (fun i => L.letter (pin i) x) pinned.nodup_toList).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
        simp [pin, value, ha]
  have hfree : (∏ j ∈ unbound.image free, L.letter (state j) x) = ∏ i ∈ unbound, value x i := by
    rw [Finset.prod_image free_injective]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [value, freePort i hi]
  rw [← mul_assoc, hpin, hfree]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ isPinned (value x)).symm

/-- A finite family of exact pointwise products is a special case. -/
theorem tame_of_finite_equality_products {q : ℕ} [NeZero q] {Γ ι : Type} [Finite ι] (L : Lettering q Γ)
    (factors : ι → Fin q → Qbar) (covers : ∀ word : List (Fin q), ∃ t : ι, ∀ x,
      (word.map fun a => L.letter a x).prod = factors t x)
    (p : Palette Qbar q) (right : p.right = []) (equalities : p.equalities = true) : L.Tame p :=
  L.tame_of_finite_equality_products_up_to_scalar factors (fun word => by
    obtain ⟨t, ht⟩ := covers word
    exact ⟨t, 1, fun x => (ht x).trans (one_mul _).symm⟩) p right equalities

end Undec.Lettering
