module

public import Undec.Group.HNN.Inverse

/-! The integer pair and window counts on an HNN extension. -/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup)
open scoped Pointwise

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- A pair is trivial when its exponents agree and its class contains the identity. -/
def PairClass.IsTrivial (p : PairClass G) : Prop :=
  p.1 = p.2.1 ∧ (1 : G) ∈ p.2.2

/-- The indicator of a trivial pair. -/
noncomputable def PairClass.trivialIndicator (p : PairClass G) : ℤ := by
  classical
  exact if p.IsTrivial then 1 else 0

/-- The indicator that the signs of a pair differ. -/
def PairClass.turnIndicator (p : PairClass G) : ℤ :=
  if p.1 = p.2.1 then 0 else 1

/-- In the paper's convention a trivial pair contributes minus its sign.
Here the exponent is on the inverse of the paper's stable letter. -/
noncomputable def PairClass.pairWeight (p : PairClass G) : ℤ :=
  (p.1 : ℤ) * p.trivialIndicator

/-- The contribution of two consecutive pairs to the window count. -/
noncomputable def PairClass.windowWeight (a b : PairClass G) : ℤ :=
  a.trivialIndicator * b.turnIndicator - a.turnIndicator * b.trivialIndicator

@[simp] theorem invertPairClass_trivial (p : PairClass G) :
    (invertPairClass p).IsTrivial ↔ p.IsTrivial := by
  simp [PairClass.IsTrivial, invertPairClass, eq_comm]

@[simp] theorem invertPairClass_trivialIndicator (p : PairClass G) :
    (invertPairClass p).trivialIndicator = p.trivialIndicator := by
  classical
  by_cases h : p.IsTrivial
  · have hinv := (invertPairClass_trivial p).2 h
    simp [PairClass.trivialIndicator, h, hinv]
  · have hinv := (not_congr (invertPairClass_trivial p)).2 h
    simp [PairClass.trivialIndicator, h, hinv]

@[simp] theorem invertPairClass_turnIndicator (p : PairClass G) :
    (invertPairClass p).turnIndicator = p.turnIndicator := by
  simp [PairClass.turnIndicator, invertPairClass, eq_comm]

@[simp] theorem invertPairClass_pairWeight (p : PairClass G) :
    (invertPairClass p).pairWeight = -p.pairWeight := by
  classical
  rw [PairClass.pairWeight, invertPairClass_trivialIndicator, PairClass.pairWeight]
  change ((-p.2.1 : ℤˣ) : ℤ) * p.trivialIndicator = _
  by_cases hs : p.1 = p.2.1
  · simp [hs]
  · simp [PairClass.trivialIndicator, PairClass.IsTrivial, hs]

@[simp] theorem invertPairClass_windowWeight (p q : PairClass G) :
    (invertPairClass q).windowWeight (invertPairClass p) = -p.windowWeight q := by
  simp only [PairClass.windowWeight, invertPairClass_trivialIndicator,
    invertPairClass_turnIndicator, neg_sub, mul_comm]

/-- Sum a contribution over adjacent entries of a list. -/
def adjacentSum {α : Type*} (weight : α → α → ℤ) : List α → ℤ
  | a :: b :: l => weight a b + adjacentSum weight (b :: l)
  | _ => 0

theorem adjacentSum_append_singleton {α : Type*} (weight : α → α → ℤ)
    (l : List α) (a : α) :
    adjacentSum weight (l ++ [a]) =
      adjacentSum weight l + ((l.getLast?.map fun b => weight b a).getD 0) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => simp [adjacentSum]
    | cons c l =>
      simp only [List.cons_append, adjacentSum, List.getLast?_cons_cons] at ih ⊢
      rw [ih, add_assoc]

theorem adjacentSum_reverse_map_neg {α : Type*} (weight : α → α → ℤ) (op : α → α)
    (hweight : ∀ a b, weight (op b) (op a) = -weight a b) (l : List α) :
    adjacentSum weight ((l.map op).reverse) = -adjacentSum weight l := by
  induction l with
  | nil => simp [adjacentSum]
  | cons a l ih =>
    cases l with
    | nil => simp [adjacentSum]
    | cons b l =>
      have hlast : (((b :: l).map op).reverse).getLast? = some (op b) := by
        simp [List.getLast?_reverse]
      rw [List.map_cons, List.reverse_cons, adjacentSum_append_singleton, ih, hlast]
      simp [adjacentSum, hweight, add_comm]

/-- The pair count on a list of pair classes. -/
noncomputable def pairTotal (l : List (PairClass G)) : ℤ :=
  (l.map PairClass.pairWeight).sum

/-- The window count on a list of pair classes. -/
noncomputable def windowTotal (l : List (PairClass G)) : ℤ :=
  adjacentSum PairClass.windowWeight l

theorem pairTotal_reverse_map_invert (l : List (PairClass G)) :
    pairTotal ((l.map invertPairClass).reverse) = -pairTotal l := by
  simp only [pairTotal, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def,
    invertPairClass_pairWeight]
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

theorem windowTotal_reverse_map_invert (l : List (PairClass G)) :
    windowTotal ((l.map invertPairClass).reverse) = -windowTotal l :=
  adjacentSum_reverse_map_neg _ _ invertPairClass_windowWeight l

/-- Choose a reduced word for an element by taking Mathlib's normal form. -/
noncomputable def reducedRepresentative (φ : A ≃* B) (g : HNNExtension G A B φ) :
    ReducedWord G A B :=
  let d := Classical.choice (HNNExtension.NormalWord.TransversalPair.nonempty G A B)
  ((HNNExtension.NormalWord.equiv φ d) g).toReducedWord

@[simp] theorem prod_reducedRepresentative (φ : A ≃* B) (g : HNNExtension G A B φ) :
    (reducedRepresentative φ g).prod φ = g :=
  (HNNExtension.NormalWord.equiv φ _).symm_apply_apply g

/-- Number of trivial pairs of sign minus, less those of sign plus. -/
noncomputable def pairCount (φ : A ≃* B) (g : HNNExtension G A B φ) : ℤ :=
  pairTotal (pairClasses A B (reducedRepresentative φ g).toList)

/-- Number of trivial pairs followed by an opposite sign, less those preceded by one. -/
noncomputable def windowCount (φ : A ≃* B) (g : HNNExtension G A B φ) : ℤ :=
  windowTotal (pairClasses A B (reducedRepresentative φ g).toList)

theorem pairCount_prod (φ : A ≃* B) (w : ReducedWord G A B) :
    pairCount φ (w.prod φ) = pairTotal (pairClasses A B w.toList) := by
  exact congrArg pairTotal (signs_and_classes φ (prod_reducedRepresentative φ (w.prod φ))).2.2

theorem windowCount_prod (φ : A ≃* B) (w : ReducedWord G A B) :
    windowCount φ (w.prod φ) = windowTotal (pairClasses A B w.toList) := by
  exact congrArg windowTotal (signs_and_classes φ (prod_reducedRepresentative φ (w.prod φ))).2.2

theorem pairCount_inv (φ : A ≃* B) (g : HNNExtension G A B φ) :
    pairCount φ g⁻¹ = -pairCount φ g := by
  let w := reducedRepresentative φ g
  have hw : w.prod φ = g := prod_reducedRepresentative φ g
  rw [← hw, ← prod_inverse φ w, pairCount_prod, pairCount_prod]
  exact (congrArg pairTotal (pairClasses_inverseSyllables w.head w.toList)).trans
    (pairTotal_reverse_map_invert _)

theorem windowCount_inv (φ : A ≃* B) (g : HNNExtension G A B φ) :
    windowCount φ g⁻¹ = -windowCount φ g := by
  let w := reducedRepresentative φ g
  have hw : w.prod φ = g := prod_reducedRepresentative φ g
  rw [← hw, ← prod_inverse φ w, windowCount_prod, windowCount_prod]
  exact (congrArg windowTotal (pairClasses_inverseSyllables w.head w.toList)).trans
    (windowTotal_reverse_map_invert _)

end Undec.HNN
