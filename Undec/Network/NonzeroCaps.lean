module

public import Undec.Network.CloseBoundary
public import Undec.Network.StandardPalettes
public import Undec.Network.ThreeValueCaps
public import Undec.Network.FiveValueCaps
public import Undec.Network.EqualitySelectorHard
public import Undec.Medial.CableSelectorClosure

/-! Closing the capped selectors and retaining a marked occurrence of the switch. -/

@[expose] public section

open scoped BigOperators

namespace Undec

namespace Network.EqualitySelectorClosure

/-- Closing two ports against equality sums the tensor on their diagonal. -/
theorem equalityContract {K : Type} [CommSemiring K] {q : ℕ} (F : (Fin 2 → Fin q) → K) :
    (∑ b : Fin 2 → Fin q, F b * (equality K q 2).table (b ∘ (Fin.revPerm : Fin 2 ≃ Fin 2))) =
      ∑ x : Fin q, F (fun _ => x) := by
  let term (b : Fin 2 → Fin q) := F b * (equality K q 2).table (b ∘ (Fin.revPerm : Fin 2 ≃ Fin 2))
  calc
    _ = ∑ xy : Fin q × Fin q, term (twoStates q xy) := (Equiv.sum_comp (twoStates q) term).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · have he : twoStates q (x, x) = fun _ => x := by
          funext i
          fin_cases i <;> rfl
        change term (twoStates q (x, x)) = _
        rw [he]
        have hx : (equality K q 2).table (fun _ => x) = 1 :=
          (equality_table (K := K) (fun _ => x)).trans (ite_eq_left rfl)
        exact (congrArg (F (fun _ => x) * ·) hx).trans (mul_one _)
      · intro y _ h
        change term (twoStates q (x, y)) = 0
        have reverse : (twoStates q (x, y)) ∘ (Fin.revPerm : Fin 2 ≃ Fin 2) = ![y, x] := by
          funext i
          fin_cases i <;> rfl
        have hy : (equality K q 2).table (![y, x] : Fin 2 → Fin q) = 0 :=
          (equality_table (K := K) ![y, x]).trans (ite_eq_right h)
        have hz := (congrArg (fun b : Fin 2 → Fin q => (equality K q 2).table b) reverse).trans hy
        exact (congrArg (F (twoStates q (x, y)) * ·) hz).trans (mul_zero _)
      · simp

theorem payload_trace {K : Type} [CommSemiring K] (q : ℕ) :
    (∑ x : Fin q, ∑ y : Fin q,
      (payload K q).table (Fin.append (m := 2) (n := 2) (fun _ => x) (fun _ => y))) =
      (q : K) * ((q : K) + 1) := by
  have entry (x y : Fin q) :
      (payload K q).table (Fin.append (m := 2) (n := 2) (fun _ => x) (fun _ => y)) =
        (if x = y then 1 else 0) + 1 := by
    rw [table_payload]
    change (if x = y ∧ x = y then (1 : K) else 0) + (if x = x ∧ y = y then 1 else 0) = _
    simp
  simp only [entry, Finset.sum_add_distrib]
  have inner (x : Fin q) : (∑ y : Fin q, if x = y then (1 : K) else 0) = 1 := by simp
  simp [inner, nsmul_eq_mul, mul_add, add_comm]

end Network.EqualitySelectorClosure

namespace Code.Realizes

open Network.EqualitySelectorClosure (equalityContract payload_trace)
open Medial.RestrictedCables (junction junctionContract selectBits payload_natural)

theorem closeEquality {K : Type} [CommSemiring K] {q n : ℕ} {c : Code} {p : Palette K q}
    {V : (Fin (n + 2) → Fin q) → K} (h : c.Realizes p V) (j : Fin p.right.length)
    (hj : p.right.get j = equality K q 2) :
    (c.closeBoundaryTail n j.val).Realizes p
      (fun a => ∑ x : Fin q, V (Fin.append a (fun _ => x))) :=
  (h.close j (equality K q 2).table hj).congr fun a => equalityContract (fun b => V (Fin.append a b))

theorem closeJunction {K : Type} [CommSemiring K] {n : ℕ} {c : Code} {p : Palette K 2}
    {V : (Fin (n + 4) → Fin 2) → K} (h : c.Realizes p V) (j : Fin p.right.length)
    (hj : p.right.get j = junction K) :
    (c.closeBoundaryTail n j.val).Realizes p
      (fun a => V (Fin.append a (selectBits 0)) + V (Fin.append a (selectBits 1))) :=
  (h.close j (junction K).table hj).congr fun a => junctionContract (fun b => V (Fin.append a b))

theorem closeLoop {K : Type} [CommSemiring K] {q : ℕ} {c : Code} {p : Palette K q} (factor : K)
    (h : c.Realizes p (fun a => factor * (Network.EqualitySelectorClosure.payload K q).table a))
    (j : Fin p.right.length) (hj : p.right.get j = equality K q 2) :
    let t := (c.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork p ∧ holant p t = factor * ((q : K) * ((q : K) + 1)) := by
  have h₂ := h.closeEquality (n := 2) j hj
  have h₀ := h₂.closeEquality (n := 0) j hj
  obtain ⟨hn, hv⟩ := h₀.closed
  refine ⟨hn, hv.trans ?_⟩
  simp only [← Finset.mul_sum]
  exact congrArg (factor * ·) (payload_trace q)

theorem closeCableLoop {K : Type} [CommSemiring K] {c : Code} {p : Palette K 2} (factor : K)
    (h : c.Realizes p (fun a => factor * (Medial.RestrictedCables.payload K).table a))
    (j : Fin p.right.length) (hj : p.right.get j = junction K) :
    let t := (c.closeBoundaryTail 4 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork p ∧ holant p t = factor * 6 := by
  have h₄ := h.closeJunction (n := 4) j hj
  have h₀ := h₄.closeJunction (n := 0) j hj
  obtain ⟨hn, hv⟩ := h₀.closed
  refine ⟨hn, hv.trans ?_⟩
  have append_empty (b : Fin 4 → Fin 2) : Fin.append (Fin.elim0 : Fin 0 → Fin 2) b = b := by
    funext i
    have hi : Fin.natAdd 0 i = i := Fin.ext (by simp)
    exact (congrArg (Fin.append Fin.elim0 b) hi.symm).trans (Fin.append_right _ _ i)
  simp only [append_empty, ← mul_add, payload_natural (K := K), ← Nat.cast_add]
  congr 1

end Code.Realizes

open SmallPresentationStatements (FP Word)

namespace TwoValues

open Medial.RestrictedCables (selector junction selectorClosure_table)
open Network.BipartiteCaps (testString_realizes_with_hub)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem family_realizes_loop (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ c.Realizes (bipartiteSetting.family (background P) (switch w))
      (Medial.RestrictedCables.payload Qbar).table := by
  rw [family_eq P w]
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  let hub : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, width, hw, hp, hc, side, value⟩ :=
    testString_realizes_with_hub P hn hi w trivial p rfl (fun i => (cappingTiles_mem P (K := Qbar) w i).1)
      (fun i => (cappingTiles_mem P (K := Qbar) w i).2) (selector Qbar).table hub rfl
  have h : c.Realizes p (selector Qbar).table :=
    ⟨width, hw, hp, fun _ hd => by obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd; exact hi ▸ side i, value⟩
  exact ⟨c.closeBoundaryTail 8 j.val, hc,
    (h.close (n := 8) j (junction Qbar).table rfl).congr selectorClosure_table⟩

include hn hi in
theorem family_not_vanishes (w : Word n) (trivial : P.wordProblem w) :
    ¬ (bipartiteSetting.family (background P) (switch w)).Vanishes 0 := by
  obtain ⟨c, hc, h⟩ := family_realizes_loop P hn hi w trivial
  rw [family_eq P w] at h ⊢
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  have he : c.Realizes p (fun a => 1 * (Medial.RestrictedCables.payload Qbar).table a) :=
    h.congr fun _ => (one_mul _).symm
  obtain ⟨hv, value⟩ := he.closeCableLoop 1 j rfl
  intro vanish
  have hz := vanish _ hv hc
  change holant p _ = 0 at hz
  rw [value] at hz
  norm_num at hz

end TwoValues

namespace ThreeValues

open Network.EqualitySelectorClosure (payload selectorThree_sum_states)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem family_realizes_loop (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
      c.Realizes (holantSetting.family (background P) (switch w)) (fun a => scalar * (payload Qbar 3).table a) := by
  rw [family_eq P w]
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hw, hp, hc, width, side, scalar, hs, value⟩ := palette_realizes_selector P hn hi w trivial
  have h : c.Realizes p (fun a => scalar * (StandardSwitch.selectorThree Qbar).table a) :=
    ⟨width, hw, hp, fun _ hd => by obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd; exact hi ▸ side i, value⟩
  refine ⟨c.closeBoundaryTail 4 j.val, hc, scalar, hs,
    (h.closeEquality (n := 4) j rfl).congr fun a => ?_⟩
  rw [← Finset.mul_sum, selectorThree_sum_states]

include hn hi in
theorem family_not_vanishes (w : Word n) (trivial : P.wordProblem w) :
    ¬ (holantSetting.family (background P) (switch w)).Vanishes 0 := by
  obtain ⟨c, hc, scalar, hs, h⟩ := family_realizes_loop P hn hi w trivial
  rw [family_eq P w] at h ⊢
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨hv, value⟩ := h.closeLoop scalar j rfl
  intro vanish
  have hz := vanish _ hv hc
  rw [value] at hz
  exact mul_ne_zero hs (by norm_num [holantSetting]) hz

end ThreeValues

namespace FiveValues

open Network.EqualitySelectorClosure (payload table_payload)

/-- A nonzero multiple of the loop tensor, with the original switch label still present. -/
def HasMarkedLoopCap (p : Palette Qbar 5) : Prop :=
  ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
    c.Realizes p (fun a => scalar * (payload Qbar 5).table a)

/-- Close the selector with two equality ties, keeping all structural rows binary. -/
theorem realizes_loop_binary_of_selector_cap {left : List (Signature Qbar 5)}
    (cap : HasMarkedSelectorCap (allEqualitiesPalette left)) :
    HasMarkedLoopCap (binaryEqualityPalette left) := by
  let p := binaryEqualityPalette left
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hw, hp, hc, binary, width, side, scalar, hs, value⟩ :=
    cap
  have hf : c.WellFormed p := c.wellFormed_binary_of_allEqualities hw binary
  have h : c.Realizes p (fun a => scalar * (Fourier.selector 2 3).table a) :=
    ⟨width, hf, hp, fun _ hd => by obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd; exact hi ▸ side i,
      fun a => (gadgetValue_binaryEquality_eq_all hf a).trans (value a)⟩
  have close₂ := h.closeEquality (n := 6) j rfl
  have close₄ := close₂.closeEquality (n := 4) j rfl
  refine ⟨(c.closeBoundaryTail 6 j.val).closeBoundaryTail 4 j.val,
    hc,
    scalar * 6, mul_ne_zero hs (by norm_num), close₄.congr fun a => ?_⟩
  change Fin 4 → Fin 5 at a
  have hread (x y : Fin 5) :
      Fin.append (m := 6) (n := 2) (Fin.append (m := 4) (n := 2) a (fun _ => x)) (fun _ => y) =
        Fin.append a ![x, x, y, y] := by
    funext i
    fin_cases i <;> rfl
  have hpayload : (Fourier.loopPayload 5).table a = (payload Qbar 5).table a :=
    (table_payload (K := Qbar) a).symm
  simp only [← Finset.mul_sum, mul_assoc]
  apply congrArg (scalar * ·)
  refine (Eq.trans ?_ (Fourier.selector_joined_pairs a)).trans (congrArg (6 * ·) hpayload)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun b : Fin 8 → Fin 5 => (Fourier.selector 2 3).table b) (hread x y)

/-- Closing the marked loop proves nonvanishing in the all-equalities palette. -/
theorem not_vanishes_of_marked_binary_loop {left : List (Signature Qbar 5)}
    (cap : HasMarkedLoopCap (binaryEqualityPalette left)) :
    ¬(allEqualitiesPalette left).Vanishes 0 := by
  let p := binaryEqualityPalette left
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hc, scalar, hs, h⟩ := cap
  obtain ⟨hv, value⟩ := h.closeLoop scalar j rfl
  intro vanish
  have hz := vanish _ ⟨hv.1, Code.wellFormed_allEqualities_of_binary hv.2.1, hv.2.2⟩ hc
  have he := (value.symm.trans (holant_binaryEquality_eq_all hv.2.1)).trans hz
  exact mul_ne_zero hs (by norm_num) he

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

local notation "Family" => Setting.family (cspSetting ω) (background P hn hi)

include hω

theorem family_realizes_loop_binary (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
      c.Realizes (binaryEqualityPalette (Family (switch P hn hi w)).left)
        (fun a => scalar * (payload Qbar 5).table a) :=
  realizes_loop_binary_of_selector_cap (family_realizes_selector_binary P hn hi ω hω w trivial)

theorem family_realizes_loop (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
      c.Realizes (Family (switch P hn hi w)) (fun a => scalar * (payload Qbar 5).table a) := by
  obtain ⟨c, hc, scalar, hs, h⟩ := family_realizes_loop_binary P hn hi ω hω w trivial
  exact ⟨c, hc, scalar, hs, h.width, Code.wellFormed_allEqualities_of_binary h.wellFormed, h.plane, h.structural,
    fun a => (gadgetValue_binaryEquality_eq_all h.wellFormed a).symm.trans (h.value a)⟩

theorem family_not_vanishes (w : Word n) (trivial : P.wordProblem w) :
    ¬ (Family (switch P hn hi w)).Vanishes 0 :=
  not_vanishes_of_marked_binary_loop (family_realizes_loop_binary P hn hi ω hω w trivial)

end FiveValues

end Undec
