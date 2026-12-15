module

public import Undec.Group.Quasimorphism
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-! Reversal of positive bit strings for a stable letter and an involution. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

variable {G : Type*} [Group G]

/-- The two positive letters corresponding to a stable letter and an involution. -/
def positiveDegrees (a u : G) : Fin 2 → G := ![a, a⁻¹ * u]

/-- Conjugated inverse of the automorphism that inverts the stable letter. -/
def reverseValue (flip : G ≃* G) (a g : G) : G := a⁻¹ * (flip g)⁻¹ * a

@[simp] theorem reverseValue_one (flip : G ≃* G) (a : G) : reverseValue flip a 1 = 1 := by
  simp [reverseValue]

theorem reverseValue_mul (flip : G ≃* G) (a x y : G) :
    reverseValue flip a (x * y) = reverseValue flip a y * reverseValue flip a x := by
  simp only [reverseValue, map_mul, mul_inv_rev]
  group

private theorem reverseValue_letter (flip : G ≃* G) (a u : G)
    (ha : flip a = a⁻¹) (hu : flip u = u) (sq : u * u = 1) (i : Fin 2) :
    reverseValue flip a (positiveDegrees a u i) = positiveDegrees a u i := by
  have invu : u⁻¹ = u := inv_eq_of_mul_eq_one_right sq
  fin_cases i <;> simp [reverseValue, positiveDegrees, ha, hu, invu, mul_assoc]

theorem reverseProd (flip : G ≃* G) (a u : G)
    (ha : flip a = a⁻¹) (hu : flip u = u) (sq : u * u = 1) (w : List (Fin 2)) :
    (w.reverse.map (positiveDegrees a u)).prod =
      reverseValue flip a (w.map (positiveDegrees a u)).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, reverseValue_mul,
      reverseValue_letter flip a u ha hu sq]

theorem reverseProd_eq_one_iff (flip : G ≃* G) (a u : G)
    (ha : flip a = a⁻¹) (hu : flip u = u) (sq : u * u = 1) (w : List (Fin 2)) :
    (w.reverse.map (positiveDegrees a u)).prod = 1 ↔ (w.map (positiveDegrees a u)).prod = 1 := by
  constructor
  · intro h
    rw [← List.reverse_reverse w, reverseProd flip a u ha hu sq, h, reverseValue_one]
  · intro h
    rw [reverseProd flip a u ha hu sq, h, reverseValue_one]

/-- The homogeneous count of a bit string equals the count of its reversal. -/
theorem reverseProd_count (flip : G ≃* G) (a u : G)
    (ha : flip a = a⁻¹) (hu : flip u = u) (sq : u * u = 1) (f : Quasimorphism G)
    (hf : Quasimorphism.Homogeneous f) (hflip : ∀ g, f ((flip g)⁻¹) = f g) (w : List (Fin 2)) :
    f (w.reverse.map (positiveDegrees a u)).prod = f (w.map (positiveDegrees a u)).prod := by
  rw [reverseProd flip a u ha hu sq]
  let g := (w.map (positiveDegrees a u)).prod
  change f (a⁻¹ * (flip g)⁻¹ * a) = f g
  have conj := f.map_conj hf ((flip g)⁻¹) a⁻¹
  rw [inv_inv] at conj
  exact conj.trans (hflip g)

end Undec.Reflection.TwoValues
