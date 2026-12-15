module

public import Undec.Group.HNN.Inverse

/-! Splicing reduced HNN words and isolating the middle that cancels. -/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup toSubgroupEquiv)

variable {G : Type*} [Group G] {A B : Subgroup G}

abbrev ReducedChain (A B : Subgroup G) (l : List (Syllable G)) : Prop :=
  l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)

/-- The pair between two lists, when both lists are nonempty. -/
def junctionClass (A B : Subgroup G) (l r : List (Syllable G)) : Option (PairClass G) := do
  let a ← l.getLast?
  let b ← r.head?
  return pairClass A B a b

theorem pairClasses_append (A B : Subgroup G) (l r : List (Syllable G)) :
    pairClasses A B (l ++ r) =
      pairClasses A B l ++ (junctionClass A B l r).toList ++ pairClasses A B r := by
  induction l with
  | nil => simp [pairClasses, junctionClass]
  | cons a l ih =>
    cases l with
    | nil => cases r <;> simp [pairClasses, junctionClass]
    | cons b l =>
      simpa only [List.cons_append, pairClasses, junctionClass, List.getLast?_cons_cons] using
        congrArg (List.cons (pairClass A B a b)) ih

/-- Multiply the last base coefficient on the right, when there is a stable letter. -/
def appendCoefficient : List (Syllable G) → G → List (Syllable G)
  | [], _ => []
  | [a], y => [(a.1, a.2 * y)]
  | a :: b :: l, y => a :: appendCoefficient (b :: l) y

@[simp] theorem appendCoefficient_append_singleton (l : List (Syllable G))
    (a : Syllable G) (y : G) :
    appendCoefficient (l ++ [a]) y = l ++ [(a.1, a.2 * y)] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l =>
      simpa only [List.cons_append, appendCoefficient] using congrArg (List.cons b) ih

@[simp] theorem map_sign_appendCoefficient (l : List (Syllable G)) (y : G) :
    (appendCoefficient l y).map Prod.fst = l.map Prod.fst := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ => simp

@[simp] theorem pairClasses_appendCoefficient (A B : Subgroup G) (l : List (Syllable G))
    (y : G) : pairClasses A B (appendCoefficient l y) = pairClasses A B l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ =>
    rw [appendCoefficient_append_singleton, pairClasses_append_singleton,
      pairClasses_append_singleton]
    cases l.getLast? <;> rfl

theorem appendCoefficient_chain {l : List (Syllable G)} (hl : ReducedChain A B l) (y : G) :
    ReducedChain A B (appendCoefficient l y) := by
  induction l using List.reverseRecOn with
  | nil => exact hl
  | append_singleton l a _ =>
    rw [appendCoefficient_append_singleton]
    obtain ⟨hpre, _, hjoin⟩ := List.isChain_append.mp hl
    refine hpre.append (List.isChain_singleton _) ?_
    intro b hb c hc
    simp only [List.head?_cons, Option.mem_some_iff] at hc
    subst c
    exact hjoin b hb a (by simp)

theorem syllableProduct_appendCoefficient (φ : A ≃* B) (l : List (Syllable G))
    (hl : l ≠ []) (y : G) :
    syllableProduct φ (appendCoefficient l y) = syllableProduct φ l * of y := by
  induction l using List.reverseRecOn with
  | nil => exact (hl rfl).elim
  | append_singleton l a _ =>
    simp only [appendCoefficient_append_singleton, syllableProduct_append,
      syllableProduct_cons, syllableProduct_nil, mul_one, map_mul, mul_assoc]

/-- Splice two portions with a base coefficient between them. If the first portion is
empty, the coefficient belongs to the head of the resulting expression. -/
def splice (l : List (Syllable G)) (y : G) (r : List (Syllable G)) : List (Syllable G) :=
  appendCoefficient l y ++ r

/-- The initial coefficient of the spliced expression, given the original head. -/
def spliceHead (g : G) (l : List (Syllable G)) (y : G) : G :=
  if l = [] then g * y else g

theorem splice_eval (φ : A ≃* B) (g y : G) (l r : List (Syllable G)) :
    of (spliceHead g l y) * syllableProduct φ (splice l y r) =
      (of g * syllableProduct φ l) * (of y * syllableProduct φ r) := by
  by_cases hl : l = []
  · simp [hl, spliceHead, splice, appendCoefficient, mul_assoc]
  · simp [spliceHead, splice, hl, syllableProduct_append,
      syllableProduct_appendCoefficient, mul_assoc]

theorem stablePower_mul_of (φ : A ≃* B) (u : ℤˣ) (x : toSubgroup A B u) :
    stablePower φ u * of (x : G) =
      of (toSubgroupEquiv φ u x : G) * stablePower φ u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [show stablePower φ 1 = t from by simp [stablePower]]
    exact HNNExtension.t_mul_of x
  · rw [show stablePower φ (-1) = t⁻¹ from by simp [stablePower]]
    exact HNNExtension.inv_t_mul_of x

private theorem eq_neg_of_ne_units {u v : ℤˣ} (h : u ≠ v) : u = -v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

private theorem splice_chain_of_noPinch {l r : List (Syllable G)} {h : G}
    (hl : ReducedChain A B l) (hr : ReducedChain A B r)
    (hnopin : ∀ a ∈ l.getLast?, ∀ b ∈ r.head?,
      ¬ (a.1 = -b.1 ∧ a.2 * h ∈ toSubgroup A B a.1)) :
    ReducedChain A B (splice l h r) := by
  refine (appendCoefficient_chain hl h).append hr ?_
  induction l using List.reverseRecOn with
  | nil => simp [appendCoefficient]
  | append_singleton l a _ =>
    intro a' ha' b hb hmem
    simp only [appendCoefficient_append_singleton, List.getLast?_append_cons,
      List.getLast?_singleton, Option.mem_some_iff] at ha'
    subst a'
    have ha : a ∈ (l ++ [a]).getLast? := by simp
    by_contra hne
    exact hnopin a ha b hb ⟨eq_neg_of_ne_units hne, hmem⟩

private theorem pinch_eval (φ : A ≃* B) (a b : Syllable G) (h : G)
    (hs : a.1 = -b.1) (hm : a.2 * h ∈ toSubgroup A B a.1) :
    syllableProduct φ [a] * of h * syllableProduct φ [b] =
      of ((toSubgroupEquiv φ a.1 ⟨a.2 * h, hm⟩ : G) * b.2) := by
  have hb : b.1 = -a.1 := by rw [hs, neg_neg]
  simp only [syllableProduct_cons, syllableProduct_nil, mul_one, hb]
  rw [show stablePower φ a.1 * of a.2 * of h =
    stablePower φ a.1 * of (a.2 * h) by simp [mul_assoc]]
  rw [stablePower_mul_of φ a.1 ⟨a.2 * h, hm⟩, stablePower_neg]
  simp [mul_assoc]

/-- Removing junction pinches leaves a head and tail with a single base coefficient
between them. The removed portions have equally many stable letters, and their
product with the original junction coefficient is the new base coefficient. -/
structure ProductDecomposition (φ : A ≃* B) (l r : List (Syllable G)) (h : G) where
  leftHead : List (Syllable G)
  leftMiddle : List (Syllable G)
  rightMiddle : List (Syllable G)
  rightTail : List (Syllable G)
  coefficient : G
  left_split : l = leftHead ++ leftMiddle
  right_split : r = rightMiddle ++ rightTail
  middle_length : leftMiddle.length = rightMiddle.length
  middle_eval :
    syllableProduct φ leftMiddle * of h * syllableProduct φ rightMiddle = of coefficient
  spliced_chain : ReducedChain A B (splice leftHead coefficient rightTail)

theorem exists_productDecomposition (φ : A ≃* B) (l r : List (Syllable G)) (h : G)
    (hl : ReducedChain A B l) (hr : ReducedChain A B r) :
    Nonempty (ProductDecomposition φ l r h) := by
  classical
  induction l using List.reverseRecOn generalizing r h with
  | nil =>
    exact ⟨⟨[], [], [], r, h, rfl, rfl, rfl, by simp, hr⟩⟩
  | append_singleton l a ih =>
    cases r with
    | nil =>
      exact ⟨⟨l ++ [a], [], [], [], h, by simp, rfl, rfl, by simp,
        by simpa [splice] using appendCoefficient_chain hl h⟩⟩
    | cons b r =>
      by_cases hp : a.1 = -b.1 ∧ a.2 * h ∈ toSubgroup A B a.1
      · let z := (toSubgroupEquiv φ a.1 ⟨a.2 * h, hp.2⟩ : G) * b.2
        obtain ⟨d⟩ := ih r z (List.IsChain.left_of_append hl) (List.IsChain.tail hr)
        refine ⟨⟨d.leftHead, d.leftMiddle ++ [a], b :: d.rightMiddle, d.rightTail,
          d.coefficient, ?_, ?_, ?_, ?_, d.spliced_chain⟩⟩
        · rw [← List.append_assoc, ← d.left_split]
        · rw [List.cons_append, ← d.right_split]
        · simp [d.middle_length]
        · rw [syllableProduct_append, syllableProduct_cons]
          calc
            _ = syllableProduct φ d.leftMiddle *
                (syllableProduct φ [a] * of h * syllableProduct φ [b]) *
                syllableProduct φ d.rightMiddle := by simp [mul_assoc]
            _ = _ := by rw [pinch_eval φ a b h hp.1 hp.2]; exact d.middle_eval
      · refine ⟨⟨l ++ [a], [], [], b :: r, h, by simp, rfl, rfl, by simp, ?_⟩⟩
        refine splice_chain_of_noPinch hl hr ?_
        intro a' ha' b' hb'
        simp only [List.getLast?_append_cons, List.getLast?_singleton, List.head?_cons,
          Option.mem_some_iff] at ha' hb'
        subst a'
        subst b'
        exact hp

namespace ProductDecomposition

variable {φ : A ≃* B} {l r : List (Syllable G)} {h : G}
variable (d : ProductDecomposition φ l r h)

/-- The reduced product from the two surviving portions. -/
def word (g : G) : ReducedWord G A B :=
  ⟨spliceHead g d.leftHead d.coefficient, splice d.leftHead d.coefficient d.rightTail,
    d.spliced_chain⟩

theorem word_prod (g : G) :
    (d.word g).prod φ =
      (of g * syllableProduct φ l) * (of h * syllableProduct φ r) := by
  rw [prod_eq_head_mul_syllableProduct]
  change of (spliceHead g d.leftHead d.coefficient) *
      syllableProduct φ (splice d.leftHead d.coefficient d.rightTail) = _
  rw [splice_eval, congrArg (syllableProduct φ) d.left_split,
    congrArg (syllableProduct φ) d.right_split, syllableProduct_append, syllableProduct_append]
  rw [← d.middle_eval]
  simp only [mul_assoc]

private theorem middle_forms (hl : ReducedChain A B l) (hr : ReducedChain A B r) :
    ∃ w w' : ReducedWord G A B,
      w.prod φ = w'.prod φ ∧
      w.toList = appendCoefficient (inverseSyllables (1 : G) d.leftMiddle) d.coefficient ∧
      w'.toList = d.rightMiddle := by
  have hleft : ReducedChain A B d.leftMiddle :=
    List.IsChain.right_of_append (d.left_split ▸ hl)
  have hright : ReducedChain A B d.rightMiddle :=
    List.IsChain.left_of_append (d.right_split ▸ hr)
  let q : ReducedWord G A B := ⟨1, d.leftMiddle, hleft⟩
  let inv := ReducedWord.inverse q
  let w : ReducedWord G A B :=
    ⟨spliceHead (h⁻¹ * inv.head) inv.toList d.coefficient,
      appendCoefficient inv.toList d.coefficient,
      appendCoefficient_chain inv.chain d.coefficient⟩
  let w' : ReducedWord G A B := ⟨1, d.rightMiddle, hright⟩
  refine ⟨w, w', ?_, rfl, rfl⟩
  have hw : w.prod φ = (of h)⁻¹ * inv.prod φ * of d.coefficient := by
    have ev := splice_eval φ (h⁻¹ * inv.head) d.coefficient inv.toList []
    simpa [w, splice, prod_eq_head_mul_syllableProduct, mul_assoc] using ev
  rw [hw, prod_inverse φ q]
  change (of h)⁻¹ * (q.prod φ)⁻¹ * of d.coefficient = w'.prod φ
  simp only [q, w', prod_eq_head_mul_syllableProduct, map_one, one_mul]
  rw [← d.middle_eval]
  group

/-- The two canceled portions have reversed signs with the opposite exponents. -/
theorem middle_signs (hl : ReducedChain A B l) (hr : ReducedChain A B r) :
    d.rightMiddle.map Prod.fst = (d.leftMiddle.map fun a => -a.1).reverse := by
  obtain ⟨w, w', hp, hw, hw'⟩ := d.middle_forms hl hr
  have hs := (signs_and_classes φ hp).1
  rw [hw, hw', map_sign_appendCoefficient] at hs
  rw [← hs]
  generalize d.leftMiddle = l'
  generalize (1 : G) = g
  induction l' generalizing g with
  | nil => rfl
  | cons a l' ih =>
    rcases a with ⟨u, y⟩
    simp [inverseSyllables, ih]

/-- The two canceled portions have opposite pair class lists. -/
theorem middle_classes (hl : ReducedChain A B l) (hr : ReducedChain A B r) :
    pairClasses A B d.rightMiddle = ((pairClasses A B d.leftMiddle).map invertPairClass).reverse := by
  obtain ⟨w, w', hp, hw, hw'⟩ := d.middle_forms hl hr
  have hc := (signs_and_classes φ hp).2.2
  rw [hw, hw', pairClasses_appendCoefficient, pairClasses_inverseSyllables] at hc
  exact hc.symm

end ProductDecomposition

end Undec.HNN
