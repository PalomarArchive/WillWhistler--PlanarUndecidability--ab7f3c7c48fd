module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Chain

/-! Choosing inverse degrees independently in a word on two small cyclic factors. -/

@[expose] public section

namespace Undec

open scoped Pointwise

variable {Γ : Type*} [Group Γ]

/-- If all factors commute, reversing their order does not change the product. -/
theorem isConj_orderedProd_inverse_of_commute {n : ℕ} (g : Fin n → Γ)
    (commutes : ∀ i j, Commute (g i) (g j)) :
    IsConj (List.ofFn g).prod (List.ofFn fun i => (g i)⁻¹).prod⁻¹ := by
  have pairwise : (List.ofFn g).Pairwise Commute := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    simpa only [List.getElem_ofFn] using commutes ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
  have same := (List.reverse_perm (List.ofFn g)).symm.prod_eq' pairwise
  rw [List.prod_reverse_noncomm, List.map_ofFn] at same
  rw [show (List.ofFn g).prod = (List.ofFn fun i => (g i)⁻¹).prod⁻¹ from same]

private def inverseChoices (g : Γ) : Set (Γ × Γ) := {(g, g⁻¹), (g⁻¹, g)}

@[simp] private theorem inverseChoices_inv (g : Γ) : inverseChoices g⁻¹ = inverseChoices g := by
  ext p
  simp [inverseChoices, or_comm]

@[simp] private theorem inverseChoices_one : inverseChoices (1 : Γ) = 1 := by
  simp [inverseChoices]
  rfl

private theorem inverseChoices_square (g : Γ) (hs : g * g = 1) :
    inverseChoices g * inverseChoices g = 1 := by
  have hi := inv_eq_of_mul_eq_one_right hs
  simp [inverseChoices, hi, hs]
  rfl

private theorem inverseChoices_cube (g : Γ) (hc : g ^ 3 = 1) :
    inverseChoices g ⊆ inverseChoices g * inverseChoices g := by
  have square : g * g = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_succ, pow_zero, one_mul] using hc
  have inverse_square : g⁻¹ * g⁻¹ = g := by
    rw [← mul_inv_rev, square, inv_inv]
  intro p hp
  simp only [inverseChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Set.mem_mul.mpr ⟨(g⁻¹, g), by simp [inverseChoices], (g⁻¹, g),
      by simp [inverseChoices], Prod.ext inverse_square square⟩
  · exact Set.mem_mul.mpr ⟨(g, g⁻¹), by simp [inverseChoices], (g, g⁻¹),
      by simp [inverseChoices], Prod.ext square inverse_square⟩

private def alternatingPairs (b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => b :: (!b) :: alternatingPairs b n

private theorem alternating_shape (b : Bool) (word : List Bool)
    (alternates : List.IsChain (· ≠ ·) ((!b) :: word)) :
    ∃ n, word = alternatingPairs b n ∨ word = alternatingPairs b n ++ [b] := by
  induction word using List.twoStepInduction with
  | nil => exact ⟨0, Or.inl rfl⟩
  | singleton c =>
      have different := List.isChain_pair.mp alternates
      have eq : c = b := by cases b <;> cases c <;> simp_all
      subst c
      exact ⟨0, Or.inr rfl⟩
  | cons_cons c d word ih _ =>
      obtain ⟨bc, tail⟩ := List.isChain_cons_cons.mp alternates
      have eq : c = b := by cases b <;> cases c <;> simp_all
      subst c
      obtain ⟨bd, tail⟩ := List.isChain_cons_cons.mp tail
      have eq : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      obtain ⟨n, hn⟩ := ih tail
      refine ⟨n + 1, hn.imp ?_ ?_⟩ <;> intro eq <;> simp only [alternatingPairs, List.cons_append, ← eq]

private def degree (u s : Γ) (b : Bool) := if b then s else u

private theorem alternatingPairs_reading (u s : Γ) (b : Bool) (n : ℕ) :
    ((degree u s b, (degree u s b)⁻¹) * (degree u s (!b), (degree u s (!b))⁻¹)) ^ n ∈
      ((alternatingPairs b n).map (inverseChoices ∘ degree u s)).prod := by
  induction n with
  | zero => simp [alternatingPairs]
  | succ n ih =>
      rw [pow_succ', alternatingPairs, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        ← mul_assoc]
      exact Set.mul_mem_mul (Set.mul_mem_mul (by simp [inverseChoices]) (by simp [inverseChoices])) ih

private theorem isConj_mul_rotate (a b : Γ) : IsConj (a * b) (b * a) :=
  isConj_iff.mpr ⟨a⁻¹, by simp⟩

private theorem alternating_choice (u s : Γ) (word : List Bool)
    (alternates : List.IsChain (· ≠ ·) word) :
    ∃ p ∈ (word.map (inverseChoices ∘ degree u s)).prod, IsConj p.1 p.2⁻¹ := by
  cases word with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons b word =>
      have augmented : List.IsChain (· ≠ ·) ((!b) :: b :: word) :=
        List.isChain_cons_cons.mpr ⟨by cases b <;> decide, alternates⟩
      obtain ⟨n, shape⟩ := alternating_shape b (b :: word) augmented
      let a := degree u s b
      let d := degree u s (!b)
      let p : Γ × Γ := ((a, a⁻¹) * (d, d⁻¹)) ^ n
      have reads : p ∈ ((alternatingPairs b n).map (inverseChoices ∘ degree u s)).prod :=
        alternatingPairs_reading u s b n
      have forward : p.1 = (a * d)^n := map_pow (MonoidHom.fst Γ Γ) _ n
      have backward : p.2 = (a⁻¹ * d⁻¹)^n := map_pow (MonoidHom.snd Γ Γ) _ n
      rcases shape with even | odd
      · rw [even]
        refine ⟨p, reads, ?_⟩
        rw [forward, backward, ← inv_pow, mul_inv_rev, inv_inv, inv_inv]
        exact (isConj_mul_rotate a d).pow n
      · rw [odd, List.map_append, List.prod_append]
        refine ⟨p * (a, a⁻¹), Set.mul_mem_mul reads (by simp [a, inverseChoices]), ?_⟩
        change IsConj (p.1 * a) (p.2 * a⁻¹)⁻¹
        rw [forward, backward, mul_inv_rev, inv_inv, ← inv_pow, mul_inv_rev, inv_inv, inv_inv]
        have slides : SemiconjBy a (d * a) (a * d) := (mul_assoc a d a).symm
        rw [(slides.pow_right n).eq]

private theorem two_cycle_choices (u s : Γ) (hu : u * u = 1) (hs : s * s = 1 ∨ s ^ 3 = 1)
    (word : List Bool) : ∃ p ∈ (word.map (inverseChoices ∘ degree u s)).prod, IsConj p.1 p.2⁻¹ := by
  let readings (w : List Bool) := (w.map (inverseChoices ∘ degree u s)).prod
  change ∃ p ∈ readings word, IsConj p.1 p.2⁻¹
  induction length : word.length using Nat.strong_induction_on generalizing word with
  | h length ih =>
      by_cases chain : List.IsChain (· ≠ ·) word
      · exact alternating_choice u s word chain
      have repeatLetter : ∃ left right b, word = left ++ b :: b :: right := by
        by_contra! noRepeat
        apply chain
        rw [List.isChain_iff_forall_rel_of_append_cons_cons]
        intro a b left right eq same
        subst b
        exact noRepeat left right a eq
      obtain ⟨left, right, b, rfl⟩ := repeatLetter
      have shrink {w : List Bool} (short : w.length < (left ++ b :: b :: right).length)
          (subset : readings w ⊆ readings (left ++ b :: b :: right)) :
          ∃ p ∈ readings (left ++ b :: b :: right), IsConj p.1 p.2⁻¹ := by
        obtain ⟨p, hp, hc⟩ := ih w.length (short.trans_eq length) w rfl
        exact ⟨p, subset hp, hc⟩
      have delete (square : degree u s b * degree u s b = 1) :
          readings (left ++ right) = readings (left ++ b :: b :: right) := by
        simp only [readings, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          Function.comp_apply, ← mul_assoc, inverseChoices_square _ square, mul_one]
      cases b with
      | false =>
          exact shrink (w := left ++ right) (by simp only [List.length_append, List.length_cons]; omega)
            (delete hu).le
      | true =>
          rcases hs with square | cube
          · exact shrink (w := left ++ right) (by simp only [List.length_append, List.length_cons]; omega)
              (delete square).le
          · apply shrink (w := left ++ true :: right) (by simp)
            simp only [readings, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
              Function.comp_apply, degree, ite_true]
            rw [← mul_assoc (inverseChoices s) (inverseChoices s)]
            exact Set.mul_subset_mul (Set.Subset.refl _)
              (Set.mul_subset_mul (inverseChoices_cube s cube) (Set.Subset.refl _))

private theorem binary_pattern (u s : Γ) (word : List Γ)
    (degrees : ∀ g ∈ word, g = 1 ∨ g = u ∨ g = s ∨ g = s⁻¹) :
    ∃ pattern : List Bool,
      (word.map inverseChoices).prod = (pattern.map (inverseChoices ∘ degree u s)).prod := by
  induction word with
  | nil => exact ⟨[], rfl⟩
  | cons g word ih =>
      obtain ⟨pattern, eq⟩ := ih (fun t ht => degrees t (List.mem_cons_of_mem _ ht))
      rcases degrees g List.mem_cons_self with rfl | rfl | rfl | rfl
      · exact ⟨pattern, by simpa using eq⟩
      · exact ⟨false :: pattern, by simp [degree, eq]⟩
      · exact ⟨true :: pattern, by simp [degree, eq]⟩
      · exact ⟨true :: pattern, by simp [degree, eq]⟩

/-- If the degrees lie among `1`, `u`, `s` and `s⁻¹`, with `u² = 1` and `s² = 1`
or `s³ = 1`, two independent sign choices have conjugate-inverse ordered products. -/
theorem exists_inverse_word_choices_two_cycles {n : ℕ} (g : Fin n → Γ) (u s : Γ)
    (hu : u * u = 1) (hs : s * s = 1 ∨ s ^ 3 = 1)
    (degrees : ∀ i, g i = 1 ∨ g i = u ∨ g i = s ∨ g i = s⁻¹) :
    ∃ a b : Fin n → Γ, (∀ i, (a i = g i ∧ b i = (g i)⁻¹) ∨ (a i = (g i)⁻¹ ∧ b i = g i)) ∧
      IsConj (List.ofFn a).prod (List.ofFn b).prod⁻¹ := by
  obtain ⟨pattern, eq⟩ := binary_pattern u s (List.ofFn g) (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact degrees i)
  obtain ⟨p, hp, hc⟩ := two_cycle_choices u s hu hs pattern
  rw [← eq, List.map_ofFn] at hp
  obtain ⟨choice, hprod⟩ := Set.mem_prod_list_ofFn.mp hp
  refine ⟨fun i => (choice i).val.1, fun i => (choice i).val.2, ?_, ?_⟩
  · intro i
    simpa [inverseChoices, Prod.ext_iff] using (choice i).property
  · have forward : (List.ofFn fun i => (choice i).val.1).prod = p.1 := by
      have mapped := congrArg (MonoidHom.fst Γ Γ) hprod
      rw [map_list_prod, List.map_ofFn] at mapped
      exact mapped
    have backward : (List.ofFn fun i => (choice i).val.2).prod = p.2 := by
      have mapped := congrArg (MonoidHom.snd Γ Γ) hprod
      rw [map_list_prod, List.map_ofFn] at mapped
      exact mapped
    rw [forward, backward]
    exact hc

end Undec
