module

public import Undec.Group.HNN.GroupedStems

/-! The pad separation estimates in the symmetric associated-subgroup lemma. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open TwoLetters (Involutions Dihedral v₀ u₀ u₁ u₂ turn stems swapOuter)
open Stems (C₂ marker marker_ne_one Protected PowerGap)
open InvolutionWords (evaluate flipIndex)
open scoped Pointwise

variable {n : ℕ}

abbrev mirrorStems (n : ℕ) : Subgroup Involutions := (swapOuter.comp (stems n)).range

/-- The pad of Section 7.3, with the generator index starting at zero. -/
def symmetricPad (j : Fin n) : Involutions := (u₂ * u₀) ^ (j.val + 6)

@[simp] theorem swapOuter_symmetricPad (j : Fin n) : swapOuter (symmetricPad j) = (symmetricPad j)⁻¹ := by
  simp only [symmetricPad, map_pow, map_mul, TwoLetters.swapOuter_u₀, TwoLetters.swapOuter_u₂, ← inv_pow]
  simp [mul_inv_rev]

private def padWord : ℕ → List (Fin 3)
  | 0 => []
  | k + 1 => 2 :: 0 :: padWord k

private theorem padWord_reduced (k : ℕ) : InvolutionWords.IsReduced (padWord k) := by
  induction k with
  | zero => exact List.isChain_nil
  | succ k ih =>
    cases k with
    | zero => simp [padWord, List.isChain_cons_cons]
    | succ k =>
      exact List.isChain_cons_cons.mpr ⟨by decide, List.isChain_cons_cons.mpr ⟨by decide, ih⟩⟩

private theorem padWord_eval (k : ℕ) : evaluate (padWord k) = (u₂ * u₀) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [padWord, ih, pow_succ', mul_assoc]

private theorem padWord_length (k : ℕ) : (padWord k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [padWord, ih]; omega

private theorem padWord_take (k : ℕ) (hk : 3 ≤ k) : (padWord k).take 5 = [2, 0, 2, 0, 2] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rfl

private theorem prefix_short (k : ℕ) (hk : 3 ≤ k) {p q c : List (Fin 3)}
    (he : p ++ q = padWord k) (hr : InvolutionWords.IsReduced (p ++ c))
    (hs : evaluate (p ++ c) ∈ (stems n).range) : p.length ≤ 4 := by
  by_contra h
  have htake := congrArg (List.take 5) he
  rw [List.take_append_of_le_length (by omega : 5 ≤ p.length), padWord_take k hk] at htake
  have hp := (List.take_prefix 5 p).trans (List.prefix_append p c)
  rw [htake] at hp
  obtain ⟨r, h⟩ := hp
  apply TwoLetters.prefix_notMem_stems (n := n) r
  · change InvolutionWords.IsReduced ([2, 0, 2, 0, 2] ++ r)
    rw [h]
    exact hr
  · change evaluate ([2, 0, 2, 0, 2] ++ r) ∈ (stems n).range
    rw [h]
    exact hs

private def reverseFlip (l : List (Fin 3)) : List (Fin 3) := l.reverse.map flipIndex

private theorem reverseFlip_reduced {l : List (Fin 3)} (h : InvolutionWords.IsReduced l) :
    InvolutionWords.IsReduced (reverseFlip l) :=
  InvolutionWords.reduced_map_flipIndex (InvolutionWords.reduced_reverse h)

private theorem reverseFlip_append (l r : List (Fin 3)) :
    reverseFlip (l ++ r) = reverseFlip r ++ reverseFlip l := by
  simp [reverseFlip]

private theorem evaluate_reverseFlip (l : List (Fin 3)) :
    evaluate (reverseFlip l) = swapOuter ((evaluate l)⁻¹) := by simp [reverseFlip]

private theorem reverseFlip_pad (l : List (Fin 3)) (hl : InvolutionWords.IsReduced l) (j : Fin n)
    (he : evaluate l = symmetricPad j) : reverseFlip l = padWord (j.val + 6) := by
  apply InvolutionWords.eq_of_eval_eq (reverseFlip_reduced hl) (padWord_reduced _)
  rw [evaluate_reverseFlip, he, map_inv, swapOuter_symmetricPad, inv_inv, padWord_eval]
  rfl

/-- A symmetric pad cannot split into a stem word followed by a reflected stem word. -/
theorem pad_notMem_stems_mul_mirror (j : Fin n) :
    symmetricPad j ∉ ((stems n).range : Set Involutions) * (mirrorStems n : Set Involutions) := by
  intro h
  obtain ⟨x, hx, y, hy, hprod⟩ := Set.mem_mul.mp h
  obtain ⟨l, hl, hleft⟩ := InvolutionWords.exists_reduced x
  obtain ⟨r, hr, hright⟩ := InvolutionWords.exists_reduced y
  obtain ⟨p, q, c, hp, hq, hred, he⟩ := InvolutionWords.exists_cancel l r hl hr
  have heval : evaluate (p ++ q) = symmetricPad j := by rw [he, hleft, hright, hprod]
  have heq : p ++ q = padWord (j.val + 6) := by
    apply InvolutionWords.eq_of_eval_eq hred (padWord_reduced _)
    rw [heval, padWord_eval]
    rfl
  have hs : p.length ≤ 4 := prefix_short (j.val + 6) (by omega) heq (hp ▸ hl)
    (hp ▸ (hleft ▸ hx))
  have hrev : reverseFlip q ++ reverseFlip p = padWord (j.val + 6) := by
    rw [← reverseFlip_append]
    exact reverseFlip_pad _ hred j heval
  have hrrev : InvolutionWords.IsReduced (reverseFlip q ++ reverseFlip c.reverse) := by
    rw [← reverseFlip_append, ← hq]
    exact reverseFlip_reduced hr
  have hrmem : evaluate (reverseFlip q ++ reverseFlip c.reverse) ∈ (stems n).range := by
    rw [← reverseFlip_append, ← hq, evaluate_reverseFlip, hright]
    obtain ⟨s, hs⟩ := hy
    refine ⟨s⁻¹, ?_⟩
    rw [map_inv, ← hs]
    change (stems n s)⁻¹ = swapOuter ((swapOuter (stems n s))⁻¹)
    rw [map_inv, TwoLetters.swapOuter_involutive]
  have hq' := prefix_short (j.val + 6) (by omega) hrev hrrev hrmem
  simp [reverseFlip] at hq'
  have hlen := congrArg List.length heq
  simp [padWord_length] at hlen
  omega

private def alternating (s : Bool) : ℕ → List (Dihedral ⊕ C₂)
  | 0 => []
  | k + 1 => (if s then [Sum.inr marker, Sum.inl v₀] else [Sum.inl v₀, Sum.inr marker]) ++ alternating s k

private theorem alternating_reduced (s : Bool) (k : ℕ) : BinaryCoproduct.IsReduced (alternating s k) := by
  induction k with
  | zero => exact BinaryCoproduct.isReduced_nil
  | succ k ih =>
    cases k with
    | zero =>
      cases s <;> simp [alternating, BinaryCoproduct.IsReduced, BinaryCoproduct.Nontrivial,
        BinaryCoproduct.side]
    | succ k =>
      cases s <;> exact BinaryCoproduct.isReduced_cons_cons.mpr
        ⟨by simp [BinaryCoproduct.Nontrivial], by decide,
          BinaryCoproduct.isReduced_cons_cons.mpr ⟨by simp [BinaryCoproduct.Nontrivial], by decide, ih⟩⟩

private theorem alternating_prod (s : Bool) (k : ℕ) :
    BinaryCoproduct.product (alternating s k) = (if s then u₂ * u₀ else u₀ * u₂) ^ k := by
  induction k with
  | zero => simp [alternating]
  | succ k ih => cases s <;> simp [alternating, ih, pow_succ', u₀, u₂, mul_assoc]

private theorem alternating_not_protected (s : Bool) (k : ℕ) :
    ¬ Protected turn none (alternating s (k + 1)) := by
  cases s <;> cases k <;>
    simp [alternating, Protected, PowerGap, TwoLetters.v₀_ne_turn_zpow]

private theorem even_turn_notMem_stems {k : ℤ} (hk : k ≠ 0) :
    (u₂ * u₀) ^ k ∉ (stems n).range := by
  intro h
  have exists_alternating : ∃ s k', BinaryCoproduct.product (alternating s (k' + 1)) = (u₂ * u₀) ^ k := by
    cases k with
    | ofNat k =>
      cases k with
      | zero => exact (hk rfl).elim
      | succ k =>
        refine ⟨true, k, ?_⟩
        change _ = (u₂ * u₀) ^ ((k + 1 : ℕ) : ℤ)
        rw [zpow_natCast, alternating_prod]
        rfl
    | negSucc k =>
      refine ⟨false, k, ?_⟩
      rw [zpow_negSucc, ← inv_pow]
      simp [alternating_prod, mul_inv_rev]
  obtain ⟨s, k', he⟩ := exists_alternating
  exact alternating_not_protected s k' (Stems.protected_of_mem_stem_range (n := n) turn
    TwoLetters.turn_zpow_injective (alternating_reduced s (k' + 1)) (he ▸ h))

/-- Distinct symmetric pads have quotient outside the reflected stem subgroup. -/
theorem pads_distinct_mirror (i j : Fin n) (hij : i ≠ j) :
    (symmetricPad i)⁻¹ * symmetricPad j ∉ mirrorStems n := by
  rintro ⟨s, hs⟩
  have h := congrArg swapOuter hs
  simp only [MonoidHom.comp_apply, TwoLetters.swapOuter_involutive (stems n s), map_mul, map_inv,
    swapOuter_symmetricPad, inv_inv] at h
  let k : ℤ := (i.val : ℤ) - (j.val : ℤ)
  have hk : k ≠ 0 := by
    intro hzero
    apply hij
    exact Fin.ext (by simpa [k, sub_eq_zero] using hzero)
  apply even_turn_notMem_stems (n := n) hk
  refine ⟨s, h.trans ?_⟩
  have he : (i.val : ℤ) + 6 - ((j.val : ℤ) + 6) = k := by dsimp [k]; omega
  rw [← he, zpow_sub]
  simp [symmetricPad, ← zpow_natCast]

end Undec.ThreeInvolutions
