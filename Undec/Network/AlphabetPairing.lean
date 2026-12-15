module

public import Undec.Network.Lettering

/-! Standard letterings and the inverse-degree pairing. -/

@[expose] public section

namespace Undec

variable {q : ℕ} {Γ : Type} [Group Γ]

namespace Lettering

theorem standard_grades_holant (deg : Fin q → Γ) (involutions : ∀ i, deg i * deg i = 1) :
    (standard q deg).Grades .holant := by
  intro a nonzero
  change Fin 2 → Fin q at a
  have tensor := equality_onLetters (by decide : 0 < 2)
    (fun k : Fin 2 => (standard q deg).letter (a k))
  simp only [Fin.prod_univ_two, standard_letter] at tensor
  have same : a 0 = a 1 := by
    by_contra different
    apply nonzero
    apply tensor.trans
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : a 0 = x
    · have h' : a 1 ≠ x := fun eq => different (h.trans eq.symm)
      simp [h, h']
    · simp [h]
  change (List.ofFn fun j : Fin 2 => (deg (a j))⁻¹).prod = 1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Fin.succ_zero_eq_one, mul_one]
  rw [← same, inv_eq_of_mul_eq_one_right (involutions _), involutions]

/-- In a lettering grading binary equality, every degree has an inverse degree
among the letters. This uses the nondegeneracy of the equality pairing. -/
theorem exists_inverse_degree (L : Lettering q Γ) (h : L.Grades .holant) (i : Fin q) :
    ∃ j, L.deg j = (L.deg i)⁻¹ := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, L.letter i x ≠ 0 := by
    by_contra! hzero
    exact L.independent.ne_zero i (funext hzero)
  have pairing :
      (∑ j : Fin q, L.dualLetter j x * ∑ y : Fin q, L.letter i y * L.letter j y) = L.letter i x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (L.dualLetter _ x), ← Finset.mul_sum, L.sum_dualLetter_mul_letter]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin q, (∑ y : Fin q, L.letter i y * L.letter j y) ≠ 0 := by
    by_contra! zero
    apply hx
    rw [← pairing]
    simp [zero]
  let letters : Fin 2 → Fin q := ![i, j]
  have supported : (equality Qbar q 2).onLetters (fun k => L.letter (letters k)) ≠ 0 := by
    have eval :
      (equality Qbar q 2).onLetters (fun k => L.letter (letters k)) =
          ∑ y : Fin q, L.letter i y * L.letter j y := by
      calc
        _ = ∑ y : Fin q, ∏ k : Fin 2, L.letter (letters k) y :=
          equality_onLetters (by decide : 0 < 2) _
        _ = _ := by simp [Fin.prod_univ_two, letters]
    exact fun hz => hj (eval.symm.trans hz)
  have reads := h letters supported
  change (List.ofFn fun k : Fin 2 => (L.deg (letters k))⁻¹).prod = 1 at reads
  have eq : (L.deg i)⁻¹ * (L.deg j)⁻¹ = 1 := by
    simpa [letters, List.ofFn_succ] using reads
  exact ⟨j, (mul_inv_eq_one.mp eq).symm⟩

end Lettering

/-- Every assignment of degrees is realized by the standard bipartite lettering. -/
theorem bipartiteAlphabet (q : ℕ) (Γ : Type) [Group Γ] (g : Fin q → Γ)
    (_ : Subgroup.closure (Set.range g) = ⊤) :
    ∃ L : Lettering q Γ, L.deg = g ∧ L.Grades .bipartite :=
  ⟨Lettering.standard q g, rfl, trivial⟩

/-- A group occurring on zero or one values in the bipartite framework is abelian. -/
theorem bipartite_small_virtuallyAbelian {q : ℕ} {Γ : Type} [Group Γ]
    (hq : q ≤ 1) (h : Occurs .bipartite q Γ) : VirtuallyAbelian Γ := by
  obtain ⟨L, generates, _⟩ := h
  refine ⟨⊤, inferInstance, fun a _ b _ => ?_⟩
  have casesQ : q = 0 ∨ q = 1 := by omega
  rcases casesQ with rfl | rfl
  · have empty : Set.range L.deg = ∅ := by ext; simp
    rw [empty, Subgroup.closure_empty] at generates
    have ha : a = 1 := Subgroup.mem_bot.mp (generates ▸ (Subgroup.mem_top a))
    simp [ha]
  · have singleton : Set.range L.deg = {L.deg 0} := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        have : i = 0 := Subsingleton.elim _ _
        rw [this]
        rfl
      · rintro hg
        exact ⟨0, (Set.mem_singleton_iff.mp hg).symm⟩
    rw [singleton] at generates
    have power (x : Γ) : ∃ k : ℤ, L.deg 0 ^ k = x :=
      Subgroup.mem_closure_singleton.mp (generates ▸ (Subgroup.mem_top x))
    obtain ⟨i, rfl⟩ := power a
    obtain ⟨j, rfl⟩ := power b
    rw [← zpow_add, ← zpow_add, add_comm]

end Undec
