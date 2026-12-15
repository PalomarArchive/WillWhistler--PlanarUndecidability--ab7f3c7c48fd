module

public import Undec.Group.HNN.InvolutionWords
public import Undec.Group.HNN.TwoLetterAssociated

/-! Passing between grouped stem normal forms and the individual involutions. -/

@[expose] public section

namespace Undec.TwoLetters

open BinaryCoproduct (IsReduced product left left_injective side)
open Stems (C₂ marker marker_ne_one Protected PowerGap)
open InvolutionWords (evaluate)

variable {n : ℕ}

private def indexLeft (a : C₂ ⊕ C₂) : Fin 3 := if side a then 1 else 0

private theorem indexLeft_ne_two (a : C₂ ⊕ C₂) : indexLeft a ≠ 2 := by
  cases a <;> simp [indexLeft, side]

private theorem evaluate_left_word (l : List (C₂ ⊕ C₂)) (hl : IsReduced l) :
    evaluate (l.map indexLeft) = left (product l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl.1 a List.mem_cons_self
    specialize ih hl.tail
    cases a with
    | inl x =>
      obtain h | rfl := c₂_eq_one_or_marker x
      · exact (ha h).elim
      · simp [indexLeft, side, ih, u₀, v₀, map_mul]
    | inr x =>
      obtain h | rfl := c₂_eq_one_or_marker x
      · exact (ha h).elim
      · simp [indexLeft, side, ih, u₁, v₁, map_mul]

private noncomputable def leftWord (g : Dihedral) : List (Fin 3) :=
  (Classical.choose (BinaryCoproduct.exists_reduced_word g)).map indexLeft

private theorem leftWord_reduced (g : Dihedral) : InvolutionWords.IsReduced (leftWord g) := by
  let l := Classical.choose (BinaryCoproduct.exists_reduced_word g)
  have hl := (Classical.choose_spec (BinaryCoproduct.exists_reduced_word g)).1
  change (l.map indexLeft).IsChain (· ≠ ·)
  rw [List.isChain_map]
  exact hl.2.imp (fun a b h => by cases a <;> cases b <;> simp_all [indexLeft, side])

private theorem leftWord_evaluate (g : Dihedral) : evaluate (leftWord g) = left g := by
  have hl := Classical.choose_spec (BinaryCoproduct.exists_reduced_word g)
  exact (evaluate_left_word _ hl.1).trans (congrArg left hl.2)

private theorem leftWord_no_two (g : Dihedral) {i : Fin 3} (hi : i ∈ leftWord g) : i ≠ 2 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  exact indexLeft_ne_two a

private theorem leftWord_ne_nil {g : Dihedral} (h : g ≠ 1) : leftWord g ≠ [] := by
  intro he
  have heval := leftWord_evaluate g
  rw [he, InvolutionWords.evaluate_nil] at heval
  exact h (left_injective (heval.symm.trans (map_one left).symm))

private theorem leftWord_eq_zero_imp (g : Dihedral) (h : leftWord g = [0]) : g = v₀ := by
  have hv := leftWord_evaluate g
  rw [h] at hv
  exact left_injective (by simpa [u₀] using hv.symm)

private noncomputable def lettersOf : Dihedral ⊕ C₂ → List (Fin 3)
  | .inl g => leftWord g
  | .inr _ => [2]

private theorem lettersOf_ne_nil {a : Dihedral ⊕ C₂} (h : BinaryCoproduct.Nontrivial a) :
    lettersOf a ≠ [] := by
  cases a with
  | inl g => exact leftWord_ne_nil h
  | inr z => simp [lettersOf]

private theorem lettersOf_reduced (a : Dihedral ⊕ C₂) : InvolutionWords.IsReduced (lettersOf a) := by
  cases a with
  | inl g => exact leftWord_reduced g
  | inr z => exact List.isChain_singleton 2

private noncomputable def expand (l : List (Dihedral ⊕ C₂)) : List (Fin 3) := l.flatMap lettersOf

private theorem expand_evaluate (l : List (Dihedral ⊕ C₂)) (hl : IsReduced l) :
    evaluate (expand l) = product l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl.1 a List.mem_cons_self
    change evaluate (lettersOf a ++ expand l) = _
    rw [InvolutionWords.evaluate_append, ih hl.tail, BinaryCoproduct.product_cons]
    congr 1
    cases a with
    | inl g => exact leftWord_evaluate g
    | inr z =>
      obtain h | rfl := c₂_eq_one_or_marker z
      · exact (ha h).elim
      · simp [lettersOf, u₂]

private theorem expand_reduced (l : List (Dihedral ⊕ C₂)) (hl : IsReduced l) :
    InvolutionWords.IsReduced (expand l) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    change (lettersOf a ++ expand l).IsChain (· ≠ ·)
    refine (lettersOf_reduced a).append (ih hl.tail) ?_
    intro i hi j hj
    cases l with
    | nil => simp [expand] at hj
    | cons b l =>
      have hab : side a ≠ side b := (List.isChain_cons_cons.mp hl.2).1
      have hb : lettersOf b ≠ [] := lettersOf_ne_nil (hl.tail.1 b List.mem_cons_self)
      have hj' : j ∈ lettersOf b := by
        change j ∈ (lettersOf b ++ expand l).head? at hj
        rw [List.head?_append_of_ne_nil _ hb] at hj
        exact List.mem_of_mem_head? hj
      have hi' := List.mem_of_mem_getLast? hi
      cases a <;> cases b
      · exact (hab rfl).elim
      · have hj2 : j = 2 := by simpa [lettersOf] using hj'
        exact hj2 ▸ leftWord_no_two _ hi'
      · have hi2 : i = 2 := by simpa [lettersOf] using hi'
        exact hi2 ▸ (leftWord_no_two _ hj').symm
      · exact (hab rfl).elim

private theorem expand_starts_marker (l : List (Dihedral ⊕ C₂)) (hl : IsReduced l) {r : List (Fin 3)}
    (he : expand l = 2 :: r) : ∃ s, l = .inr marker :: s ∧ expand s = r := by
  cases l with
  | nil => simp [expand] at he
  | cons a l =>
    have ha := hl.1 a List.mem_cons_self
    cases a with
    | inl g =>
      obtain ⟨i, t, hg⟩ := List.exists_cons_of_ne_nil (leftWord_ne_nil ha)
      change leftWord g ++ expand l = _ at he
      rw [hg, List.cons_append] at he
      exact (leftWord_no_two g (hg ▸ List.mem_cons_self) (List.cons.inj he).1).elim
    | inr z =>
      obtain h | rfl := c₂_eq_one_or_marker z
      · exact (ha h).elim
      · exact ⟨l, rfl, (List.cons.inj he).2⟩

private theorem expand_starts_zero_marker (l : List (Dihedral ⊕ C₂)) (hl : IsReduced l)
    {r : List (Fin 3)} (he : expand l = 0 :: 2 :: r) :
    ∃ s, l = .inl v₀ :: s ∧ expand s = 2 :: r := by
  cases l with
  | nil => simp [expand] at he
  | cons a l =>
    have ha := hl.1 a List.mem_cons_self
    cases a with
    | inr z => simp [expand, lettersOf] at he
    | inl g =>
      obtain ⟨i, t, hg⟩ := List.exists_cons_of_ne_nil (leftWord_ne_nil ha)
      change leftWord g ++ expand l = _ at he
      rw [hg, List.cons_append] at he
      obtain ⟨hi, ht⟩ := List.cons.inj he
      subst i
      cases t with
      | nil => exact ⟨l, by rw [leftWord_eq_zero_imp g hg], ht⟩
      | cons i t =>
        have hi' : i ∈ leftWord g := by rw [hg]; simp
        exact (leftWord_no_two g hi' (List.cons.inj ht).1).elim

theorem v₀_ne_turn_zpow (k : ℤ) : v₀ ≠ turn ^ k := by
  let f : Dihedral →* C₂ := BinaryCoproduct.lift (MonoidHom.id C₂) (MonoidHom.id C₂)
  have h₀ : f v₀ = marker := by simp [f, v₀]
  have ht : f turn = 1 := by simp [f, turn, v₀, v₁]
  intro h
  have hi := congrArg f h
  rw [h₀, map_zpow, ht, one_zpow] at hi
  exact marker_ne_one hi

theorem no_powerGap_v₀ : ¬ PowerGap turn (some (.inl v₀)) := by
  rintro ⟨k, _, h⟩
  exact v₀_ne_turn_zpow k (Sum.inl.inj (Option.some.inj h))

/-- No reduced stem word starts with the third, first, third, first, third involutions. -/
theorem prefix_notMem_stems (r : List (Fin 3))
    (hr : InvolutionWords.IsReduced (2 :: 0 :: 2 :: 0 :: 2 :: r)) :
    evaluate (2 :: 0 :: 2 :: 0 :: 2 :: r) ∉ (stems n).range := by
  let x := evaluate (2 :: 0 :: 2 :: 0 :: 2 :: r)
  obtain ⟨l, hl, he⟩ := BinaryCoproduct.exists_reduced_word x
  have hh : expand l = 2 :: 0 :: 2 :: 0 :: 2 :: r :=
    InvolutionWords.eq_of_eval_eq (expand_reduced l hl) hr ((expand_evaluate l hl).trans he)
  obtain ⟨l₁, rfl, h₁⟩ := expand_starts_marker l hl hh
  obtain ⟨l₂, rfl, h₂⟩ := expand_starts_zero_marker l₁ hl.tail h₁
  obtain ⟨l₃, rfl, h₃⟩ := expand_starts_marker l₂ hl.tail.tail h₂
  obtain ⟨l₄, rfl, _⟩ := expand_starts_zero_marker l₃ hl.tail.tail.tail h₃
  intro hx
  have hp := Stems.protected_of_mem_stem_range (n := n) turn turn_zpow_injective hl
    (show product _ ∈ (stems n).range from he ▸ hx)
  simp [Protected, no_powerGap_v₀] at hp

end Undec.TwoLetters
