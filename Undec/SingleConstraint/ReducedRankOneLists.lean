module

public import Undec.SingleConstraint.RankOnePairings

/-! Pairing patterns in the reduced cyclic lists of Lemma 9.22. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

/-- Nonzero, zero-sum factors with disjoint supports at consecutive cyclic positions. -/
structure ReducedRankOneList {n : ℕ} (f : ZMod n → Fin 5 → Qbar) : Prop where
  nonzero : ∀ i, f i ≠ 0
  sum_zero : ∀ i, (∑ x, f i x) = 0
  disjoint_next : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))

private theorem subset_compl_of_disjoint {s t : Finset (Fin 5)} (h : Disjoint s t) : s ⊆ tᶜ := by
  intro x hx
  exact Finset.mem_compl.mpr fun ht => Finset.disjoint_left.mp h hx ht

private theorem intersect_of_subset_small {s t u : Finset (Fin 5)}
    (hs : 2 ≤ s.card) (ht : 2 ≤ t.card) (hu : u.card ≤ 3) (su : s ⊆ u) (tu : t ⊆ u) :
    ¬ Disjoint s t := by
  intro disjoint
  have bound := Finset.card_le_card (Finset.union_subset su tu)
  have count := Finset.card_union_eq_card_add_card.mpr disjoint
  omega

private theorem complement_small {s : Finset (Fin 5)} (card : 2 ≤ s.card) : (sᶜ).card ≤ 3 := by
  simp only [Finset.card_compl, Fintype.card_fin]
  omega

private theorem complement_of_three {s t : Finset (Fin 5)}
    (s_card : s.card = 3) (t_card : 2 ≤ t.card) (adjacent : Disjoint t s) : t = sᶜ := by
  refine Finset.eq_of_subset_of_card_le (subset_compl_of_disjoint adjacent) ?_
  simpa only [Finset.card_compl, Fintype.card_fin, s_card] using t_card

namespace ReducedRankOneList

variable {n : ℕ} {f : ZMod n → Fin 5 → Qbar} (h : ReducedRankOneList f)

include h

theorem card_ge_two (i : ZMod n) : 2 ≤ (rankOneSupport (f i)).card :=
  rankOneSupport_card_ge_two (h.nonzero i) (h.sum_zero i)

theorem card_le_three (i : ZMod n) : (rankOneSupport (f i)).card ≤ 3 :=
  (Finset.card_le_card (subset_compl_of_disjoint (h.disjoint_next i))).trans
    (complement_small (h.card_ge_two (i + 1)))

private theorem disjoint_prev (i : ZMod n) :
    Disjoint (rankOneSupport (f (i - 1))) (rankOneSupport (f i)) := by
  simpa only [sub_add_cancel] using h.disjoint_next (i - 1)

private theorem neighbors_intersect (i : ZMod n) :
    ¬ Disjoint (rankOneSupport (f (i - 1))) (rankOneSupport (f (i + 1))) :=
  intersect_of_subset_small (h.card_ge_two (i - 1)) (h.card_ge_two (i + 1))
    (complement_small (h.card_ge_two i)) (subset_compl_of_disjoint (h.disjoint_prev i))
    (subset_compl_of_disjoint (h.disjoint_next i).symm)

private theorem pair_two {i j : ZMod n} (ci : (rankOneSupport (f i)).card = 2)
    (cj : (rankOneSupport (f j)).card = 2)
    (intersect : ¬ Disjoint (rankOneSupport (f i)) (rankOneSupport (f j))) :
    rankOnePairing (f i) (f j) ≠ 0 :=
  rankOnePairing_ne_zero_of_two_supports (h.sum_zero i) (h.sum_zero j) ci cj intersect

private theorem neighbors_of_three (i : ZMod n) (card : (rankOneSupport (f i)).card = 3) :
    rankOneSupport (f (i - 1)) = (rankOneSupport (f i))ᶜ ∧
      rankOneSupport (f (i + 1)) = (rankOneSupport (f i))ᶜ :=
  ⟨complement_of_three card (h.card_ge_two _) (h.disjoint_prev i),
    complement_of_three card (h.card_ge_two _) (h.disjoint_next i).symm⟩

private theorem pair_common_complement {i j : ZMod n} {s : Finset (Fin 5)} (card : s.card = 3)
    (at_i : rankOneSupport (f i) = sᶜ) (at_j : rankOneSupport (f j) = sᶜ) :
    rankOnePairing (f i) (f j) ≠ 0 := by
  have comp_card : (sᶜ).card = 2 := by simp [Finset.card_compl, card]
  refine h.pair_two (at_i ▸ comp_card) (at_j ▸ comp_card) ?_
  rw [at_i, at_j, Finset.not_disjoint_iff_nonempty_inter, Finset.inter_self]
  exact Finset.card_pos.mp (by omega)

theorem neighbor_pairing (i : ZMod n) (ci : (rankOneSupport (f i)).card = 3) :
    rankOnePairing (f (i - 1)) (f (i + 1)) ≠ 0 :=
  h.pair_common_complement ci (h.neighbors_of_three i ci).1 (h.neighbors_of_three i ci).2

end ReducedRankOneList

/-- There is no reduced period of length three on five values. -/
theorem no_reducedRankOneList_three (f : ZMod 3 → Fin 5 → Qbar) : ¬ ReducedRankOneList f := by
  intro h
  apply h.neighbors_intersect 0
  change Disjoint (rankOneSupport (f 2)) (rankOneSupport (f 1))
  exact (h.disjoint_next 1).symm

/-- A reduced period of length four has a nonzero pairing at one pair of opposite ports. -/
theorem reducedRankOneList_four_pairing {f : ZMod 4 → Fin 5 → Qbar} (h : ReducedRankOneList f) :
    rankOnePairing (f 0) (f 2) ≠ 0 ∨ rankOnePairing (f 1) (f 3) ≠ 0 := by
  by_cases large : ∃ i, (rankOneSupport (f i)).card = 3
  · obtain ⟨i, ci⟩ := large
    have pair := h.neighbor_pairing i ci
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      let e := ZMod.finEquiv 4
      obtain ⟨j, rfl⟩ := e.surjective i
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases positions with rfl | rfl | rfl | rfl
    · right
      change rankOnePairing (f 3) (f 1) ≠ 0 at pair
      rwa [rankOnePairing_comm] at pair
    · exact Or.inl pair
    · exact Or.inr pair
    · left
      change rankOnePairing (f 2) (f 0) ≠ 0 at pair
      rwa [rankOnePairing_comm] at pair
  · left
    have all_two (i : ZMod 4) : (rankOneSupport (f i)).card = 2 := by
      have low := h.card_ge_two i
      have high := h.card_le_three i
      have not_three : (rankOneSupport (f i)).card ≠ 3 := fun ci => large ⟨i, ci⟩
      omega
    have pair := h.pair_two (all_two (1 - 1)) (all_two (1 + 1)) (h.neighbors_intersect 1)
    simpa only [sub_self, show (1 : ZMod 4) + 1 = 2 by decide] using pair

private theorem five_multiple_eq_one {n : ℕ} (lower : 6 ≤ n) (upper : n ≤ 9) :
    ∃ k : ℕ, (k : ZMod n) * 5 = 1 := by
  have cases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩

private theorem cross_pairings_of_two {n : ℕ} {f : ZMod n → Fin 5 → Qbar}
    (lower : 6 ≤ n) (upper : n ≤ 9) (h : ReducedRankOneList f)
    (two : ∀ i, (rankOneSupport (f i)).card = 2) :
    ∃ i, rankOnePairing (f (i - 1)) (f (i + 1)) ≠ 0 ∧
      rankOnePairing (f (i - 2)) (f (i + 2)) ≠ 0 := by
  let S (i : ZMod n) := rankOneSupport (f i)
  have near (i : ZMod n) : rankOnePairing (f (i - 1)) (f (i + 1)) ≠ 0 :=
    h.pair_two (two (i - 1)) (two (i + 1)) (h.neighbors_intersect i)
  by_contra none
  have apart (j : ZMod n) : Disjoint (S j) (S (j + 4)) := by
    by_contra meet
    refine none ⟨j + 2, near _, ?_⟩
    rw [show j + 2 - 2 = j by ring, show j + 2 + 2 = j + 4 by ring]
    exact h.pair_two (two j) (two (j + 4)) meet
  have step (j : ZMod n) : S (j + 5) = S j := by
    have different : S (j + 1) ≠ S (j + 4) := by
      intro same
      have meet := h.neighbors_intersect (j + 2)
      change ¬ Disjoint (S (j + 2 - 1)) (S (j + 2 + 1)) at meet
      rw [show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring, same] at meet
      exact meet (by simpa only [show j + 3 + 1 = j + 4 by ring] using (h.disjoint_next (j + 3)).symm)
    let cover := S (j + 1) ∪ S (j + 4)
    have big : 3 ≤ cover.card := by
      by_contra! small
      have a_two : (S (j + 1)).card = 2 := two (j + 1)
      have b_two : (S (j + 4)).card = 2 := two (j + 4)
      have a_eq : S (j + 1) = cover := Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by omega)
      have b_eq : S (j + 4) = cover := Finset.eq_of_subset_of_card_le Finset.subset_union_right
        (by omega)
      exact different (a_eq.trans b_eq.symm)
    have remaining : (coverᶜ).card ≤ 2 := by
      simp only [Finset.card_compl, Fintype.card_fin]
      omega
    have first : S j ⊆ coverᶜ :=
      subset_compl_of_disjoint (Finset.disjoint_union_right.mpr ⟨h.disjoint_next j, apart j⟩)
    have second : S (j + 5) ⊆ coverᶜ := by
      apply subset_compl_of_disjoint
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · simpa only [show j + 1 + 4 = j + 5 by ring] using (apart (j + 1)).symm
      · simpa only [show j + 4 + 1 = j + 5 by ring] using (h.disjoint_next (j + 4)).symm
    exact (Finset.eq_of_subset_of_card_le second ((two (j + 5)).symm ▸ remaining)).trans
      (Finset.eq_of_subset_of_card_le first ((two j).symm ▸ remaining)).symm
  have periodic (k : ℕ) : S ((k : ZMod n) * 5) = S 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, step, ih]
  obtain ⟨k, hk⟩ := five_multiple_eq_one lower upper
  have same : S 1 = S 0 := by simpa only [hk] using periodic k
  have disjoint := h.disjoint_next 0
  change Disjoint (S 0) (S (0 + 1)) at disjoint
  rw [zero_add, same] at disjoint
  obtain ⟨x, hx⟩ : (S 0).Nonempty :=
    Finset.card_pos.mp (by change 0 < (rankOneSupport (f 0)).card; simp [two])
  exact Finset.disjoint_left.mp disjoint hx hx

private theorem cross_pairings_of_equal_three {n : ℕ} {f : ZMod n → Fin 5 → Qbar}
    (h : ReducedRankOneList f) (i : ZMod n) (card : (rankOneSupport (f i)).card = 3)
    (same : rankOneSupport (f (i + 2)) = rankOneSupport (f i))
    (pair : rankOnePairing (f i) (f (i + 2)) ≠ 0) :
    ∃ j, rankOnePairing (f (j - 1)) (f (j + 1)) ≠ 0 ∧
      rankOnePairing (f (j - 2)) (f (j + 2)) ≠ 0 := by
  have card' : (rankOneSupport (f (i + 2))).card = 3 := by simpa only [same] using card
  have left := (h.neighbors_of_three i card).1
  have right : rankOneSupport (f (i + 3)) = (rankOneSupport (f i))ᶜ := by
    simpa only [show i + 2 + 1 = i + 3 by ring, same] using (h.neighbors_of_three (i + 2) card').2
  refine ⟨i + 1, ?_, ?_⟩
  · simpa only [add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] using pair
  · have pair' := h.pair_common_complement card left right
    simpa only [show i + 1 - 2 = i - 1 by ring, show i + 1 + 2 = i + 3 by ring] using pair'

private theorem cross_pairings_of_three {n : ℕ} {f : ZMod n → Fin 5 → Qbar}
    (h : ReducedRankOneList f) (emb : Qbar →ₐ[ℚ] ℂ) (real : ∀ i x, (emb (f i x)).im = 0)
    (i : ZMod n) (card : (rankOneSupport (f i)).card = 3) :
    ∃ j, rankOnePairing (f (j - 1)) (f (j + 1)) ≠ 0 ∧
      rankOnePairing (f (j - 2)) (f (j + 2)) ≠ 0 := by
  by_cases ends_ne : rankOnePairing (f (i - 2)) (f (i + 2)) ≠ 0
  · exact ⟨i, h.neighbor_pairing i card, ends_ne⟩
  have ends := not_ne_iff.mp ends_ne
  let j := i - 2
  let k := i + 2
  let S := rankOneSupport (f i)
  have near := h.neighbors_of_three i card
  have left : rankOneSupport (f j) ⊆ S := by
    have d : Disjoint (rankOneSupport (f j)) Sᶜ := by
      rw [← near.1]
      simpa only [j, show i - 1 - 1 = i - 2 by ring] using h.disjoint_prev (i - 1)
    simpa only [compl_compl] using subset_compl_of_disjoint d
  have right : rankOneSupport (f k) ⊆ S := by
    have d : Disjoint (rankOneSupport (f k)) Sᶜ := by
      rw [← near.2]
      simpa only [k, show i + 1 + 1 = i + 2 by ring] using (h.disjoint_next (i + 1)).symm
    simpa only [compl_compl] using subset_compl_of_disjoint d
  have against_two {a b : ZMod n} (a_sub : rankOneSupport (f a) ⊆ S) (b_sub : rankOneSupport (f b) ⊆ S)
      (b_two : (rankOneSupport (f b)).card = 2) (b_orthogonal : rankOnePairing (f b) (f a) = 0) :
      rankOnePairing (f i) (f a) ≠ 0 := by
    intro ortho
    obtain ⟨t, scaled⟩ := exists_smul_of_three_support_orthogonal card (Finset.Subset.refl S) b_sub a_sub
      (h.sum_zero i) (h.sum_zero b) (h.sum_zero a) (h.nonzero b) (h.nonzero a) ortho b_orthogonal
    have tn : t ≠ 0 := by
      intro zero
      exact h.nonzero i (by simpa only [zero, zero_smul] using scaled)
    have supports := congrArg rankOneSupport scaled
    rw [rankOneSupport_smul t tn] at supports
    have same_card := congrArg Finset.card supports
    omega
  have small (a : ZMod n) (ht : (rankOneSupport (f a)).card ≠ 3) : (rankOneSupport (f a)).card = 2 := by
    have lower := h.card_ge_two a
    have upper := h.card_le_three a
    omega
  have choice : ((rankOneSupport (f j)).card = 3 ∧ rankOnePairing (f i) (f j) ≠ 0) ∨
      ((rankOneSupport (f k)).card = 3 ∧ rankOnePairing (f i) (f k) ≠ 0) := by
    by_cases jl : (rankOneSupport (f j)).card = 3
    · by_cases kl : (rankOneSupport (f k)).card = 3
      · by_cases pair_j : rankOnePairing (f i) (f j) = 0
        · refine Or.inr ⟨kl, ?_⟩
          intro pair_k
          rw [rankOnePairing_comm] at pair_j pair_k
          obtain ⟨t, scaled⟩ := exists_smul_of_three_support_orthogonal card left right (Finset.Subset.refl S)
            (h.sum_zero j) (h.sum_zero k) (h.sum_zero i) (h.nonzero k) (h.nonzero i) pair_j pair_k
          have tn : t ≠ 0 := by
            intro zero
            exact h.nonzero j (by simpa only [zero, zero_smul] using scaled)
          change rankOnePairing (f j) (f k) = 0 at ends
          rw [scaled, rankOnePairing_smul_left] at ends
          exact (mul_ne_zero tn (rankOnePairing_self_ne_zero_of_real emb (f k) (h.nonzero k) (real k))) ends
        · exact Or.inl ⟨jl, pair_j⟩
      · exact Or.inl ⟨jl, against_two left right (small k kl) ((rankOnePairing_comm (f k) (f j)).trans ends)⟩
    · have kl : (rankOneSupport (f k)).card = 3 := by
        by_contra kt
        have meet := intersect_of_subset_small (h.card_ge_two j) (h.card_ge_two k) card.le left right
        exact (h.pair_two (small j jl) (small k kt) meet) ends
      exact Or.inr ⟨kl, against_two right left (small j jl) ends⟩
  rcases choice with ⟨jl, hp⟩ | ⟨kl, hp⟩
  · have same : rankOneSupport (f j) = S := Finset.eq_of_subset_of_card_le left (by rw [jl]; exact card.le)
    have back : j + 2 = i := sub_add_cancel i 2
    apply cross_pairings_of_equal_three h j jl
    · rw [back]
      exact same.symm
    · rw [back, rankOnePairing_comm]
      exact hp
  · exact cross_pairings_of_equal_three h i card (Finset.eq_of_subset_of_card_le right (by rw [kl]; exact card.le)) hp

/-- A reduced list of length six through nine has two nonzero opposing pairings
among its five consecutive ports centered at some cyclic index. -/
theorem reducedRankOneList_has_cross_pairings {n : ℕ} {f : ZMod n → Fin 5 → Qbar}
    (lower : 6 ≤ n) (upper : n ≤ 9) (h : ReducedRankOneList f)
    (emb : Qbar →ₐ[ℚ] ℂ) (real : ∀ i x, (emb (f i x)).im = 0) :
    ∃ i, rankOnePairing (f (i - 1)) (f (i + 1)) ≠ 0 ∧
      rankOnePairing (f (i - 2)) (f (i + 2)) ≠ 0 := by
  by_cases large : ∃ i, (rankOneSupport (f i)).card = 3
  · obtain ⟨i, card⟩ := large
    exact cross_pairings_of_three h emb real i card
  · apply cross_pairings_of_two lower upper h
    intro i
    have lo := h.card_ge_two i
    have hi := h.card_le_three i
    have ne : (rankOneSupport (f i)).card ≠ 3 := fun ci => large ⟨i, ci⟩
    omega

/-- Regard a reduced list indexed by `Fin n` as a cyclically indexed list. -/
theorem reducedRankOneList_of_fin {n : ℕ} [NeZero n] {f : Fin n → Fin 5 → Qbar}
    (nonzero : ∀ i, f i ≠ 0) (sum_zero : ∀ i, (∑ x, f i x) = 0)
    (disjoint : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))) :
    ReducedRankOneList (f ∘ (ZMod.finEquiv n).symm) := by
  refine ⟨fun i => nonzero _, fun i => sum_zero _, fun i => ?_⟩
  simpa only [Function.comp_apply, map_add, map_one] using disjoint ((ZMod.finEquiv n).symm i)

/-- Reduced lists of length three indexed by `Fin 3` are impossible. -/
theorem no_reducedRankOneList_fin_three {f : Fin 3 → Fin 5 → Qbar}
    (nonzero : ∀ i, f i ≠ 0) (sum_zero : ∀ i, (∑ x, f i x) = 0)
    (disjoint : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))) : False :=
  no_reducedRankOneList_three _ (reducedRankOneList_of_fin nonzero sum_zero disjoint)

/-- The opposite-pairing result for a period indexed by `Fin 4`. -/
theorem reducedRankOneList_fin_four_pairing {f : Fin 4 → Fin 5 → Qbar}
    (nonzero : ∀ i, f i ≠ 0) (sum_zero : ∀ i, (∑ x, f i x) = 0)
    (disjoint : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))) :
    rankOnePairing (f 0) (f 2) ≠ 0 ∨ rankOnePairing (f 1) (f 3) ≠ 0 :=
  reducedRankOneList_four_pairing (reducedRankOneList_of_fin nonzero sum_zero disjoint)

open scoped Fin.CommRing in
/-- The opposing-pairing result for cyclic positions indexed by `Fin n`. -/
theorem reducedRankOneList_fin_has_cross_pairings {n : ℕ} [NeZero n] {f : Fin n → Fin 5 → Qbar}
    (lower : 6 ≤ n) (upper : n ≤ 9) (nonzero : ∀ i, f i ≠ 0) (sum_zero : ∀ i, (∑ x, f i x) = 0)
    (disjoint : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1))))
    (emb : Qbar →ₐ[ℚ] ℂ) (real : ∀ i x, (emb (f i x)).im = 0) :
    ∃ i, rankOnePairing (f (i - 1)) (f (i + 1)) ≠ 0 ∧
      rankOnePairing (f (i - 2)) (f (i + 2)) ≠ 0 := by
  obtain ⟨i, first, second⟩ := reducedRankOneList_has_cross_pairings lower upper
    (reducedRankOneList_of_fin nonzero sum_zero disjoint) emb (fun _ => real _)
  refine ⟨(ZMod.finEquiv n).symm i, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_sub, map_add, map_one] using first
  · have two : (ZMod.finEquiv n).symm (2 : ZMod n) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    simpa only [Function.comp_apply, map_sub, map_add, two] using second

end Undec.SingleConstraint
