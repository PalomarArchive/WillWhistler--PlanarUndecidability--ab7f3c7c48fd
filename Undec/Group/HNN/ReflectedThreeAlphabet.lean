module

public import Undec.Group.HNN.ReflectedTestCode

/-! The alphabet on the stable letter, its inverse, and the middle involution. -/

@[expose] public section

namespace Undec.ReflectedHNN

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval)
open ThreeInvolutions (Data Extension PresentationData stable middle flip)

variable {n m : ℕ}

/-- The stable letter and its inverse are dual. The middle involution is self-dual. -/
def threeDual : Fin 3 → Fin 3 := ![1, 0, 2]

theorem threeDual_involutive : Function.Involutive threeDual := by
  intro a
  fin_cases a <;> rfl

/-- Interpret the two positive generators in the three-letter alphabet. -/
def threePositive : Fin 2 → Fin 3 := ![0, 2]

def threeSymbol (a : Fin 2 × Bool) : Fin 3 :=
  if a.2 then threePositive a.1 else threeDual (threePositive a.1)

/-- Replace each formal inverse with its dual letter. -/
def threeCode (w : Word 2) : List (Fin 3) := w.map threeSymbol

theorem threeCode_primrec : Primrec threeCode :=
  Primrec.list_map Primrec.id ((Primrec.dom_finite threeSymbol).comp Primrec.snd).to₂

/-- Literal three-letter spellings of the cubed pair-count test. -/
def threeTestString (w : Word n) : List (Fin 3) := threeCode (testCode w)

theorem threeTestString_computable : Computable (threeTestString : Word n → List (Fin 3)) :=
  (threeCode_primrec.comp testCode_primrec).to_comp

theorem threeTestString_ne_nil (w : Word n) : threeTestString w ≠ [] := by
  simpa [threeTestString, threeCode] using testCode_ne_nil w

theorem threeTestString_linear_length (n : ℕ) :
    ∃ C D : ℕ, ∀ w : Word n, (threeTestString w).length ≤ C * w.length + D := by
  simpa only [threeTestString, threeCode, List.length_map] using testCode_linear_length n

/-- A self-dual neutral pair keeps the capping words nonempty even for an empty relator. -/
def threeCappingString (P : FP n m) (i : Fin (m + m + 1)) : List (Fin 3) :=
  threeCode ((presentation P).relator i) ++ [2, 2]

theorem threeCappingString_ne_nil (P : FP n m) (i : Fin (m + m + 1)) :
    threeCappingString P i ≠ [] := by simp [threeCappingString]

noncomputable section

variable {G : Type} [Group G] (d : Data G n)

/-- Degrees of the two isotropic letters and the remaining coordinate vector. -/
def threeDegree : Fin 3 → Extension d := ![stable d, (stable d)⁻¹, middle d]

private theorem middle_inv : (middle d)⁻¹ = middle d :=
  inv_eq_of_mul_eq_one_right (ThreeInvolutions.middle_mul_self d)

theorem threeDegree_dual (i : Fin 3) : threeDegree d (threeDual i) = (threeDegree d i)⁻¹ := by
  fin_cases i <;> simp [threeDegree, threeDual, middle_inv]

theorem threeCode_value (w : Word 2) :
    ((threeCode w).map (threeDegree d)).prod = eval ![stable d, middle d] w := by
  induction w with
  | nil => simp [threeCode]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    change threeDegree d (threeSymbol (i, b)) * ((threeCode w).map (threeDegree d)).prod = _
    rw [ih, SmallPresentationStatements.Word.eval_cons]
    fin_cases i <;> cases b <;> simp [threeSymbol, threePositive, threeDual, threeDegree, middle_inv]

private theorem threeDegree_flip_inverse (i : Fin 3) :
    (flip d (threeDegree d i))⁻¹ = threeDegree d i := by
  fin_cases i <;> simp [threeDegree, middle_inv]

/-- Reversing an alphabet word applies inversion after the HNN symmetry. -/
theorem threeDegree_reverse (w : List (Fin 3)) :
    (w.reverse.map (threeDegree d)).prod = (flip d ((w.map (threeDegree d)).prod))⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, map_mul, mul_inv_rev, threeDegree_flip_inverse]

theorem threePairCount_reverse (w : List (Fin 3)) :
    pairCount d (w.reverse.map (threeDegree d)).prod = pairCount d (w.map (threeDegree d)).prod := by
  rw [threeDegree_reverse, pairCount_inverse_flip]

variable (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "D" => PresentationData P hn hi

theorem threeCappingString_value (i : Fin (m + m + 1)) :
    ((threeCappingString P i).map (threeDegree D)).prod = 1 := by
  rw [threeCappingString, List.map_append, List.prod_append, threeCode_value, eval_relator_extension]
  simp [threeDegree]

theorem threeTestString_pairCount (w : Word n) (hw : ¬ P.wordProblem w) :
    pairCount D ((threeTestString w).map (threeDegree D)).prod = 3 := by
  rw [threeTestString, threeCode_value, testCode_pairCount P hn hi w hw]

end

end Undec.ReflectedHNN
