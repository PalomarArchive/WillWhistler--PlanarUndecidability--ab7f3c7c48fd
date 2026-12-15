module

public import Undec.Network.CSPAlphabet
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! The possible block-group degrees on at most five values. -/

@[expose] public section

namespace Undec

open scoped BigOperators

private theorem subgroup_card_three {Γ : Type} [Group Γ] (H : Subgroup Γ)
    [Finite H] (hcard : Nat.card H = 3) :
    ∃ s : Γ, s ^ 3 = 1 ∧ ∀ g ∈ H, g = 1 ∨ g = s ∨ g = s⁻¹ := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : IsCyclic H := isCyclic_of_prime_card hcard
  obtain ⟨s, generates⟩ := IsCyclic.exists_monoid_generator (α := H)
  have cube : s ^ 3 = 1 := by rw [← hcard, pow_card_eq_one']
  have ambient_cube : (s : Γ) ^ 3 = 1 := congrArg H.subtype cube
  have square : (s : Γ) ^ 2 = (s : Γ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [← pow_succ] using ambient_cube)
  refine ⟨s, ambient_cube, fun g hg => ?_⟩
  obtain ⟨n, power⟩ := generates ⟨g, hg⟩
  have residue := (pow_mod_natCard s n).trans power
  rw [hcard] at residue
  have value : (s : Γ) ^ (n % 3) = g := congrArg H.subtype residue
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with h | h | h
  · exact Or.inl (by simpa only [h, pow_zero] using value.symm)
  · exact Or.inr (Or.inl (by simpa only [h, pow_one] using value.symm))
  · exact Or.inr (Or.inr (by simpa only [h, square] using value.symm))

namespace Lettering

/-- On at most five values, the degrees either commute or lie in two
nontrivial blocks of sizes two and two or two and three. -/
theorem degree_cases_of_le_five {q : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ)
    (hc : L.Grades .csp) (hq : q ≤ 5) :
    (∀ a b : Fin q, Commute (L.deg a) (L.deg b)) ∨
      ∃ u s : Γ, u * u = 1 ∧ (s * s = 1 ∨ s ^ 3 = 1) ∧
        ∀ i, L.deg i = 1 ∨ L.deg i = u ∨ L.deg i = s ∨ L.deg i = s⁻¹ := by
  classical
  let : Fintype L.Block := Fintype.ofFinite _
  let size (b : L.Block) := Nat.card (L.blockGroup hc b)
  let active := Finset.univ.filter (fun b : L.Block => 2 ≤ size b)
  have sumSize : ∑ b : L.Block, size b = q := L.sum_natCard_blockGroup hc
  have weight : 2 * active.card ≤ q := calc
    _ = ∑ _b ∈ active, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ active, size b :=
      Finset.sum_le_sum (fun _ hb => (Finset.mem_filter.mp hb).2)
    _ ≤ ∑ b : L.Block, size b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := sumSize
  have inactive (b : L.Block) (hb : b ∉ active) : size b ≤ 1 := by
    by_contra! h
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  by_cases few : active.card ≤ 1
  · left
    intro a b
    obtain ⟨x, hx⟩ := L.degree_mem_blockGroup hc a
    obtain ⟨y, hy⟩ := L.degree_mem_blockGroup hc b
    by_cases activeX : x ∈ active
    · by_cases activeY : y ∈ active
      · have same := Finset.card_le_one_iff.mp few activeX activeY
        rw [← same] at hy
        exact L.blockGroup_commutes hc x hx hy
      · rw [eq_one_of_subgroup_card_le_one _ (inactive y activeY) hy]
        exact Commute.one_right _
    · rw [eq_one_of_subgroup_card_le_one _ (inactive x activeX) hx]
      exact Commute.one_left _
  right
  obtain ⟨x, y, distinct, cover⟩ := Finset.card_eq_two.mp (show active.card = 2 by omega)
  have sizeX : 2 ≤ size x :=
    (Finset.mem_filter.mp (show x ∈ active by rw [cover]; simp)).2
  have sizeY : 2 ≤ size y :=
    (Finset.mem_filter.mp (show y ∈ active by rw [cover]; simp)).2
  have pairSize : size x + size y ≤ 5 := calc
    _ = ∑ b ∈ ({x, y} : Finset L.Block), size b := (Finset.sum_pair distinct).symm
    _ ≤ ∑ b : L.Block, size b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = q := sumSize
    _ ≤ 5 := hq
  have cases : (size x = 2 ∧ (size y = 2 ∨ size y = 3)) ∨
      (size y = 2 ∧ (size x = 2 ∨ size x = 3)) := by omega
  have degrees (a b : L.Block) (two : size a = 2) (other : size b = 2 ∨ size b = 3)
      (blocks : active = {a, b}) :
      ∃ u s : Γ, u * u = 1 ∧ (s * s = 1 ∨ s ^ 3 = 1) ∧
        ∀ i, L.deg i = 1 ∨ L.deg i = u ∨ L.deg i = s ∨ L.deg i = s⁻¹ := by
    obtain ⟨u, usq, inA⟩ := subgroup_card_two (L.blockGroup hc a) two
    obtain ⟨s, sorder, inB⟩ : ∃ s : Γ, (s * s = 1 ∨ s ^ 3 = 1) ∧
        ∀ g ∈ L.blockGroup hc b, g = 1 ∨ g = s ∨ g = s⁻¹ := by
      rcases other with two | three
      · obtain ⟨s, ssq, inB⟩ := subgroup_card_two (L.blockGroup hc b) two
        exact ⟨s, Or.inl ssq, fun g hg => (inB g hg).imp_right Or.inl⟩
      · obtain ⟨s, scube, inB⟩ := subgroup_card_three (L.blockGroup hc b) three
        exact ⟨s, Or.inr scube, inB⟩
    refine ⟨u, s, usq, sorder, fun i => ?_⟩
    obtain ⟨c, hc'⟩ := L.degree_mem_blockGroup hc i
    by_cases large : c ∈ active
    · have which : c = a ∨ c = b := by simpa only [blocks, Finset.mem_insert,
        Finset.mem_singleton] using large
      rcases which with rfl | rfl
      · exact (inA _ hc').imp_right Or.inl
      · exact (inB _ hc').imp_right Or.inr
    · exact Or.inl (eq_one_of_subgroup_card_le_one _ (inactive c large) hc')
  rcases cases with ⟨two, other⟩ | ⟨two, other⟩
  · exact degrees x y two other cover
  · exact degrees y x two other (cover.trans (Finset.pair_comm x y))

end Lettering

end Undec
