module

public import Undec.Group.HNN.ThreeInvolutionFactors
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! The reduced words in the free product of three involutions. -/

@[expose] public section

namespace Undec.InvolutionWords

open BinaryCoproduct (left right)
open TwoLetters (Involutions Dihedral v₀ v₁ u₀ u₁ u₂)
open Stems (C₂ marker marker_ne_one)

def letter : Fin 3 → Involutions := ![u₀, u₁, u₂]

@[simp] theorem letter_zero : letter 0 = u₀ := rfl

@[simp] theorem letter_one : letter 1 = u₁ := rfl

@[simp] theorem letter_two : letter 2 = u₂ := rfl

@[simp] theorem letter_mul_self (i : Fin 3) : letter i * letter i = 1 := by
  fin_cases i <;> simp

@[simp] theorem letter_inv (i : Fin 3) : (letter i)⁻¹ = letter i :=
  inv_eq_of_mul_eq_one_right (letter_mul_self i)

def evaluate (l : List (Fin 3)) : Involutions := (l.map letter).prod

@[simp] theorem evaluate_nil : evaluate [] = 1 := rfl

@[simp] theorem evaluate_cons (i : Fin 3) (l : List (Fin 3)) :
    evaluate (i :: l) = letter i * evaluate l := rfl

@[simp] theorem evaluate_append (l r : List (Fin 3)) : evaluate (l ++ r) = evaluate l * evaluate r := by
  simp [evaluate]

@[simp] theorem evaluate_reverse (l : List (Fin 3)) : evaluate l.reverse = (evaluate l)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.reverse_cons, ih, mul_inv_rev]

abbrev IsReduced (l : List (Fin 3)) : Prop := l.IsChain (· ≠ ·)

private abbrev Family : Fin 3 → Type := fun _ => C₂

private abbrev Flat := Monoid.CoprodI Family

private def flatIn (i : Fin 3) : C₂ →* Flat := Monoid.CoprodI.of (M := Family) (i := i)

private def flatten : Involutions →* Flat :=
  BinaryCoproduct.lift (BinaryCoproduct.lift (flatIn 0) (flatIn 1)) (flatIn 2)

private def factors : Fin 3 → C₂ →* Involutions :=
  ![left.comp left, left.comp right, right]

private def unflatten : Flat →* Involutions := Monoid.CoprodI.lift factors

private theorem unflatten_flatIn (i : Fin 3) (x : C₂) :
    unflatten (flatIn i x) = factors i x := Monoid.CoprodI.lift_of factors x

private theorem unflatten_flatten : unflatten.comp flatten = MonoidHom.id Involutions := by
  apply BinaryCoproduct.hom_ext
  · apply BinaryCoproduct.hom_ext
    · apply MonoidHom.ext; intro x; simp [flatten, unflatten_flatIn, factors]
    · apply MonoidHom.ext; intro x; simp [flatten, unflatten_flatIn, factors]
  · apply MonoidHom.ext; intro x; simp [flatten, unflatten_flatIn, factors]

private theorem flatten_injective : Function.Injective flatten :=
  Function.LeftInverse.injective (g := unflatten) (DFunLike.congr_fun unflatten_flatten)

private theorem flatten_letter (i : Fin 3) : flatten (letter i) = flatIn i marker := by
  fin_cases i <;> simp [flatten, u₀, u₁, u₂, v₀, v₁]

private def asSigma (i : Fin 3) : Σ j, Family j := ⟨i, marker⟩

private def normal (l : List (Fin 3)) (hl : IsReduced l) : Monoid.CoprodI.Word Family where
  toList := l.map asSigma
  ne_one := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact marker_ne_one
  chain_ne := by rw [List.isChain_map]; exact hl

private theorem normal_prod (l : List (Fin 3)) (hl : IsReduced l) :
    (normal l hl).prod = flatten (evaluate l) := by
  simp only [Monoid.CoprodI.Word.prod, normal, List.map_map, evaluate, map_list_prod]
  congr 2
  funext i
  exact (flatten_letter i).symm

/-- Two reduced words in the three involutions agree exactly when their lists agree. -/
theorem eq_of_eval_eq {l r : List (Fin 3)} (hl : IsReduced l) (hr : IsReduced r)
    (h : evaluate l = evaluate r) : l = r := by
  let e := Monoid.CoprodI.Word.equiv (M := Family)
  have he : e.symm (normal l hl) = e.symm (normal r hr) :=
    (normal_prod l hl).trans ((congrArg flatten h).trans (normal_prod r hr).symm)
  have hj : Function.Injective asSigma := fun _ _ h => congrArg Sigma.fst h
  exact (List.map_injective_iff.mpr hj)
    (congrArg Monoid.CoprodI.Word.toList (e.symm.injective he))

/-- Every element is represented by a word with no repeated adjacent involution. -/
theorem exists_reduced (x : Involutions) : ∃ l, IsReduced l ∧ evaluate l = x := by
  let e := Monoid.CoprodI.Word.equiv (M := Family)
  let w := e (flatten x)
  let l := w.toList.map Sigma.fst
  have hl : IsReduced l := by
    change (w.toList.map Sigma.fst).IsChain (· ≠ ·)
    rw [List.isChain_map]
    exact w.chain_ne
  have he : normal l hl = w := by
    apply Monoid.CoprodI.Word.ext
    simp only [normal, l, List.map_map]
    conv_rhs => rw [← List.map_id w.toList]
    apply List.map_congr_left
    intro a ha
    obtain ⟨i, z⟩ := a
    obtain h | h := TwoLetters.c₂_eq_one_or_marker z
    · exact (w.ne_one ⟨i, z⟩ ha h).elim
    · subst z
      rfl
  refine ⟨l, hl, flatten_injective ?_⟩
  rw [← normal_prod l hl, he]
  exact e.symm_apply_apply (flatten x)

/-- Multiplying reduced words cancels a suffix from the first and its reverse from the second. -/
theorem exists_cancel (l r : List (Fin 3)) (hl : IsReduced l) (hr : IsReduced r) :
    ∃ p q c, l = p ++ c ∧ r = c.reverse ++ q ∧ IsReduced (p ++ q) ∧
      evaluate (p ++ q) = evaluate l * evaluate r := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact ⟨[], r, [], rfl, rfl, hr, by simp⟩
  | append_singleton l i ih =>
    cases r with
    | nil => exact ⟨l ++ [i], [], [], by simp, rfl, by simpa using hl, by simp⟩
    | cons j r =>
      by_cases h : i = j
      · subst j
        obtain ⟨p, q, c, hp, hq, hred, he⟩ := ih r hl.left_of_append hr.tail
        refine ⟨p, q, c ++ [i], ?_, ?_, hred, ?_⟩
        · rw [hp, List.append_assoc]
        · simp [hq]
        · rw [he, evaluate_append, evaluate_cons, evaluate_nil, mul_one, evaluate_cons]
          rw [mul_assoc, ← mul_assoc (letter i), letter_mul_self, one_mul]
      · refine ⟨l ++ [i], j :: r, [], by simp, rfl, ?_, evaluate_append _ _⟩
        exact hl.append hr (by simpa [List.getLast?_append] using h)

/-- The permutation of the first and third involutions. -/
def flipIndex : Fin 3 ≃ Fin 3 where
  toFun := fun i => i.rev
  invFun := fun i => i.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] theorem flipIndex_zero : flipIndex 0 = 2 := rfl

@[simp] theorem flipIndex_one : flipIndex 1 = 1 := rfl

@[simp] theorem flipIndex_two : flipIndex 2 = 0 := rfl

theorem reduced_map_flipIndex {l : List (Fin 3)} (hl : IsReduced l) :
    IsReduced (l.map flipIndex) := by
  change (l.map flipIndex).IsChain (· ≠ ·)
  rw [List.isChain_map]
  exact hl.imp (fun _ _ h he => h (flipIndex.injective he))

theorem reduced_reverse {l : List (Fin 3)} (hl : IsReduced l) : IsReduced l.reverse :=
  List.isChain_reverse.mpr (hl.imp fun _ _ h => Ne.symm h)

@[simp] theorem evaluate_map_flipIndex (l : List (Fin 3)) :
    evaluate (l.map flipIndex) = TwoLetters.swapOuter (evaluate l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have he : letter (flipIndex i) = TwoLetters.swapOuter (letter i) := by fin_cases i <;> simp
    simp [ih, he]

end Undec.InvolutionWords
