module

public import Undec.Group.HNN.JunctionBounds
public import Undec.Group.HNN.Splice

/-! Splitting the count of an expression across a junction. -/

@[expose] public section

namespace Undec.HNN

variable {G : Type*} [Group G] {A B : Subgroup G}

def firstSign (l : List (Syllable G)) : Option ℤˣ := l.head?.map Prod.fst

def lastSign (l : List (Syllable G)) : Option ℤˣ := l.getLast?.map Prod.fst

@[simp] theorem lastSign_appendCoefficient (l : List (Syllable G)) (g : G) :
    lastSign (appendCoefficient l g) = lastSign l := by
  simp only [lastSign, ← List.getLast?_map, map_sign_appendCoefficient]

theorem ProductDecomposition.lastSign_rightMiddle {φ : A ≃* B}
    {l r : List (Syllable G)} {h : G} (d : ProductDecomposition φ l r h)
    (hl : ReducedChain A B l) (hr : ReducedChain A B r) :
    lastSign d.rightMiddle = (firstSign d.leftMiddle).map Neg.neg := by
  simp only [lastSign, firstSign, ← List.getLast?_map, d.middle_signs hl hr,
    List.getLast?_reverse, List.head?_map, Option.map_map, Function.comp_def]

/-- Whether the optional pair is trivial. Absence gives zero contribution. -/
noncomputable def hasTrivialPair : Option (PairClass G) → Bool := by
  classical
  exact fun p => (p.map fun a => decide a.IsTrivial).getD false

/-- Whether the optional pair has different exponents. -/
def hasTurn : Option (PairClass G) → Bool :=
  fun p => (p.map fun a => decide (a.1 ≠ a.2.1)).getD false

@[simp] theorem indicator_hasTrivialPair_some (a : PairClass G) :
    indicator (hasTrivialPair (some a)) = a.trivialIndicator := by
  classical
  by_cases h : a.IsTrivial <;>
    simp [hasTrivialPair, PairClass.trivialIndicator, indicator, h]

omit [Group G] in
@[simp] theorem indicator_hasTurn_some (a : PairClass G) :
    indicator (hasTurn (some a)) = a.turnIndicator := by
  by_cases h : a.1 = a.2.1 <;>
    simp [hasTurn, PairClass.turnIndicator, indicator, h]

@[simp] theorem hasTrivialPair_map_invert (a : Option (PairClass G)) :
    hasTrivialPair (a.map invertPairClass) = hasTrivialPair a := by
  classical
  cases a with
  | none => rfl
  | some a =>
    by_cases h : a.IsTrivial
    · have hinv := (invertPairClass_trivial a).2 h
      simp [hasTrivialPair, h, hinv]
    · have hinv := (not_congr (invertPairClass_trivial a)).2 h
      simp [hasTrivialPair, h, hinv]

@[simp] theorem hasTurn_map_invert (a : Option (PairClass G)) :
    hasTurn (a.map invertPairClass) = hasTurn a := by
  cases a <;> simp [hasTurn, invertPairClass, eq_comm]

theorem matchingJunction_of_hasTrivialPair (A B : Subgroup G) (l r : List (Syllable G)) :
    hasTrivialPair (junctionClass A B l r) → matchingJunction (lastSign l) (firstSign r) := by
  classical
  cases hl : l.getLast? <;> cases hr : r.head? <;>
    simp [junctionClass, hl, hr, lastSign, firstSign, hasTrivialPair, matchingJunction,
      PairClass.IsTrivial, pairClass]
  exact fun h => (@of_decide_eq_true _ (Classical.propDecidable _) h).1

@[simp] theorem hasTurn_junctionClass (A B : Subgroup G) (l r : List (Syllable G)) :
    hasTurn (junctionClass A B l r) = turningJunction (lastSign l) (firstSign r) := by
  cases hl : l.getLast? <;> cases hr : r.head? <;>
    simp [junctionClass, hl, hr, lastSign, firstSign, hasTurn, turningJunction, pairClass]

theorem pairTotal_junctionClass (A B : Subgroup G) (l r : List (Syllable G)) :
    pairTotal (junctionClass A B l r).toList =
      exponentValue (lastSign l) * indicator (hasTrivialPair (junctionClass A B l r)) := by
  cases hl : l.getLast? with
  | none => simp [junctionClass, hl, lastSign, exponentValue, pairTotal]
  | some a =>
    cases hr : r.head? with
    | none => simp [junctionClass, hl, hr, pairTotal, hasTrivialPair, indicator]
    | some b =>
      have hj : junctionClass A B l r = some (pairClass A B a b) := by
        simp [junctionClass, hl, hr]
      rw [hj, indicator_hasTrivialPair_some]
      simp [lastSign, hl, exponentValue, pairTotal, PairClass.pairWeight, pairClass]

theorem pairTotal_append (l r : List (PairClass G)) :
    pairTotal (l ++ r) = pairTotal l + pairTotal r := by
  simp only [pairTotal, List.map_append, List.sum_append]

/-- The pair count splits as the two internal counts and the junction contribution. -/
theorem pairTotal_pairClasses_append (A B : Subgroup G) (l r : List (Syllable G)) :
    pairTotal (pairClasses A B (l ++ r)) =
      pairTotal (pairClasses A B l) + pairTotal (pairClasses A B r) +
        exponentValue (lastSign l) * indicator (hasTrivialPair (junctionClass A B l r)) := by
  rw [pairClasses_append, pairTotal_append, pairTotal_append, pairTotal_junctionClass]
  omega

private def optionWeight {α : Type*} (w : α → α → ℤ) : Option α → Option α → ℤ
  | some x, some y => w x y
  | _, _ => 0

private theorem adjacentSum_append {α : Type*} (w : α → α → ℤ) (l r : List α) :
    adjacentSum w (l ++ r) = adjacentSum w l + adjacentSum w r +
      optionWeight w l.getLast? r.head? := by
  induction l with
  | nil => simp [adjacentSum, optionWeight]
  | cons a l ih =>
    cases l with
    | nil => cases r <;> simp [adjacentSum, optionWeight, add_comm]
    | cons b l =>
      simp only [List.cons_append, adjacentSum, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      omega

private theorem adjacentSum_append_option {α : Type*} (w : α → α → ℤ)
    (l r : List α) (j : Option α) (hempty : j = none → l = [] ∨ r = []) :
    adjacentSum w (l ++ j.toList ++ r) = adjacentSum w l + adjacentSum w r +
      optionWeight w l.getLast? j + optionWeight w j r.head? := by
  cases j with
  | none =>
    rcases hempty rfl with rfl | rfl <;>
      simp [adjacentSum, optionWeight]
  | some j =>
    rw [Option.toList_some, List.append_assoc, adjacentSum_append, adjacentSum_append w [j] r]
    simp only [List.singleton_append, List.head?_cons, List.getLast?_singleton, adjacentSum,
      zero_add]
    omega

private theorem optionWeight_windowWeight (a b : Option (PairClass G)) :
    optionWeight PairClass.windowWeight a b =
      indicator (hasTrivialPair a) * indicator (hasTurn b) -
        indicator (hasTurn a) * indicator (hasTrivialPair b) := by
  cases a <;> cases b <;>
    simp only [optionWeight, PairClass.windowWeight, indicator_hasTrivialPair_some,
      indicator_hasTurn_some]
  all_goals simp [indicator, hasTrivialPair, hasTurn]

/-- The two windows at a splice are expressed by the adjacent pair and turn indicators. -/
theorem windowTotal_pairClasses_append (A B : Subgroup G) (l r : List (Syllable G)) :
    windowTotal (pairClasses A B (l ++ r)) =
      windowTotal (pairClasses A B l) + windowTotal (pairClasses A B r) +
      (indicator (hasTrivialPair ((pairClasses A B l).getLast?)) *
          indicator (turningJunction (lastSign l) (firstSign r)) -
        indicator (hasTurn ((pairClasses A B l).getLast?)) *
          indicator (hasTrivialPair (junctionClass A B l r))) +
      (indicator (hasTrivialPair (junctionClass A B l r)) *
          indicator (hasTurn ((pairClasses A B r).head?)) -
        indicator (turningJunction (lastSign l) (firstSign r)) *
          indicator (hasTrivialPair ((pairClasses A B r).head?))) := by
  rw [pairClasses_append]
  unfold windowTotal
  rw [adjacentSum_append_option, optionWeight_windowWeight, optionWeight_windowWeight,
    hasTurn_junctionClass]
  intro hj
  by_cases hl : l = []
  · left
    simp [hl, pairClasses]
  · right
    by_contra h
    have hr : r ≠ [] := fun hr => h (by simp [hr, pairClasses])
    simp [junctionClass, List.getLast?_eq_getLast_of_ne_nil hl,
      List.head?_eq_some_head hr] at hj

end Undec.HNN
