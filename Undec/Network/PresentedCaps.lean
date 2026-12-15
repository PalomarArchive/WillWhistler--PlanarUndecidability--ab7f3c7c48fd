module

public import Undec.Network.Caps
public import Undec.Group.HNN.ThreeInvolutionTestCode

/-! Passing signed presentations to the alphabet-with-duality capping interface. -/

@[expose] public section

namespace Undec.Network.Caps

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval)

variable {A : Type} {n m : ℕ}

/-- The positive alphabet word obtained by replacing a negative generator by the dual letter. -/
def interpretWord (letters : Fin n → A) (dual : A → A) (w : Word n) : List A :=
  w.map fun i => if i.2 then letters i.1 else dual (letters i.1)

@[simp] theorem interpretWord_unsigned (letters : Fin n → A) (dual : A → A) (w : List (Fin n)) :
    interpretWord letters dual (TwoLetters.unsigned w) = w.map letters := by
  simp [interpretWord, TwoLetters.unsigned, List.map_map, Function.comp_def]

theorem wordValue_eq_prod (dual : A → A) (rels : Set (List A)) (w : List A) :
    wordValue dual rels w = (w.map PresentedGroup.of).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change PresentedGroup.mk _ (FreeGroup.mk ((a, true) :: w.map (·, true))) = _
    rw [show (a, true) :: w.map (·, true) = [(a, true)] ++ w.map (·, true) from rfl,
      ← FreeGroup.mul_mk, map_mul]
    exact congrArg (PresentedGroup.of a * ·) ih

theorem wordValue_append (dual : A → A) (rels : Set (List A)) (u v : List A) :
    wordValue dual rels (u ++ v) = wordValue dual rels u * wordValue dual rels v := by
  simp only [wordValue_eq_prod, List.map_append, List.prod_append]

theorem wordValue_eq_one_of_rel (dual : A → A) (rels : Set (List A)) {w : List A} (hw : w ∈ rels) :
    wordValue dual rels w = 1 := PresentedGroup.one_of_mem ⟨⟨w, Or.inl hw⟩, rfl⟩

theorem wordValue_duality (dual : A → A) (rels : Set (List A)) (a : A) :
    wordValue dual rels [a, dual a] = 1 := PresentedGroup.one_of_mem ⟨⟨_, Or.inr ⟨a, rfl⟩⟩, rfl⟩

theorem generator_dual (dual : A → A) (rels : Set (List A)) (a : A) :
    (PresentedGroup.of (rels := presentationRelators dual rels) (dual a)) = (PresentedGroup.of a)⁻¹ := by
  have h := wordValue_duality dual rels a
  rw [wordValue_eq_prod] at h
  exact (inv_eq_of_mul_eq_one_right (by simpa only [List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] using h)).symm

theorem eval_interpretWord (letters : Fin n → A) (dual : A → A) (rels : Set (List A)) (w : Word n) :
    eval (PresentedGroup.of (rels := presentationRelators dual rels) ∘ letters) w =
      wordValue dual rels (interpretWord letters dual w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, sign⟩ := a
    rw [SmallPresentationStatements.Word.eval_cons, ih]
    change _ = wordValue dual rels ((if sign then letters i else dual (letters i)) :: interpretWord letters dual w)
    simp only [wordValue_eq_prod, List.map_cons, List.prod_cons, Function.comp_apply]
    cases sign <;> simp [generator_dual]

/-- A signed trivial word in a source presentation is a trivial alphabet word
when interpreted source relators hold in the capping presentation. -/
theorem wordValue_of_presentation (P : FP n m) (letters : Fin n → A)
    (dual : A → A) (rels : Set (List A))
    (hr : ∀ i, wordValue dual rels (interpretWord letters dual (P.relator i)) = 1)
    (w : Word n) (hw : eval (PresentedGroup.of (rels := P.relSet)) w = 1) :
    wordValue dual rels (interpretWord letters dual w) = 1 := by
  let g := PresentedGroup.of (rels := presentationRelators dual rels) ∘ letters
  let f := SmallPresentationStatements.Conversion.presentationHom P g
    (fun i => (eval_interpretWord letters dual rels _).trans (hr i))
  have h := congrArg f hw
  rw [map_one, SmallPresentationStatements.Conversion.presentationHom_eval,
    eval_interpretWord] at h
  exact h

end Undec.Network.Caps

namespace Undec.ThreeInvolutions

open SmallPresentationStatements (FP)
open Network.Caps

/-- A trivial input gives a numbered cap picture on the self-dual alphabet. -/
theorem testString_picture {n m : ℕ} (P : FP n m)
    (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
    (w : Word n) (hw : P.wordProblem w) :
    Nonempty (NumberedPicture id (orientedRelators id (Set.range (cappingString P))) (testString w)) := by
  apply numbered_picture_of_trivial id (fun _ => rfl)
  have hrel (i : Fin (m + 4)) : wordValue id (Set.range (cappingString P))
      (interpretWord id id ((presentation P).relator i)) = 1 := by
    rw [← cappingString_unsigned, interpretWord_unsigned, List.map_id]
    exact wordValue_eq_one_of_rel id _ ⟨i, rfl⟩
  have hc := wordValue_of_presentation (presentation P) id id (Set.range (cappingString P)) hrel
    (TwoLetters.unsigned (testString w)) ((testString_capping P hn hi w).1 hw)
  simpa only [interpretWord_unsigned, List.map_id] using hc

end Undec.ThreeInvolutions
