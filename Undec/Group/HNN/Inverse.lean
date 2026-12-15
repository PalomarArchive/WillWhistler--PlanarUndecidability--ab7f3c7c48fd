module

public import Undec.Group.HNN.ReducedWords
public import Mathlib.Tactic.Group

/-! Inversion of a reduced HNN expression together with its pair classes. -/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup)
open DoubleCoset (doubleCoset)
open scoped Pointwise

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- Evaluate the stable letters and their following coefficients. -/
def syllableProduct (φ : A ≃* B) (w : List (Syllable G)) : HNNExtension G A B φ :=
  (w.map fun a => stablePower φ a.1 * of a.2).prod

theorem prod_eq_head_mul_syllableProduct (φ : A ≃* B) (w : ReducedWord G A B) :
    w.prod φ = of w.head * syllableProduct φ w.toList :=
  rfl

@[simp] theorem syllableProduct_nil (φ : A ≃* B) : syllableProduct φ [] = 1 :=
  rfl

@[simp] theorem syllableProduct_cons (φ : A ≃* B) (a : Syllable G)
    (l : List (Syllable G)) :
    syllableProduct φ (a :: l) = stablePower φ a.1 * of a.2 * syllableProduct φ l :=
  rfl

theorem syllableProduct_append (φ : A ≃* B) (l r : List (Syllable G)) :
    syllableProduct φ (l ++ r) = syllableProduct φ l * syllableProduct φ r := by
  simp only [syllableProduct, List.map_append, List.prod_append]

/-- The final base coefficient of an expression. -/
def endCoefficient : G → List (Syllable G) → G
  | g, [] => g
  | _, (_, y) :: l => endCoefficient y l

/-- On reversing a word, each stable letter is inverted and its preceding
coefficient becomes its following coefficient, inverted. -/
def inverseSyllables : G → List (Syllable G) → List (Syllable G)
  | _, [] => []
  | g, (u, y) :: l => inverseSyllables y l ++ [(-u, g⁻¹)]

@[simp] theorem getLast?_inverseSyllables_cons (g : G) (a : Syllable G)
    (l : List (Syllable G)) :
    (inverseSyllables g (a :: l)).getLast? = some (-a.1, g⁻¹) := by
  rcases a with ⟨u, y⟩
  simp [inverseSyllables]

@[simp] theorem stablePower_neg (φ : A ≃* B) (u : ℤˣ) :
    stablePower φ (-u) = (stablePower φ u)⁻¹ := by
  simp [stablePower, zpow_neg]

theorem inverseSyllables_prod (φ : A ≃* B) (g : G) (l : List (Syllable G)) :
    of (endCoefficient g l)⁻¹ * syllableProduct φ (inverseSyllables g l) =
      (of g * syllableProduct φ l)⁻¹ := by
  induction l generalizing g with
  | nil => simp [endCoefficient, inverseSyllables]
  | cons a l ih =>
    rcases a with ⟨u, y⟩
    calc
      _ = (of (endCoefficient y l)⁻¹ * syllableProduct φ (inverseSyllables y l)) *
          (stablePower φ u)⁻¹ * (of g)⁻¹ := by
        simp [endCoefficient, inverseSyllables, syllableProduct_append, mul_assoc]
      _ = _ := by
        rw [ih]
        simp [mul_assoc, mul_inv_rev]

private theorem neg_eq_of_ne_units {u v : ℤˣ} (h : u ≠ v) : -v = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

theorem inverseSyllables_chain (g : G) {l : List (Syllable G)}
    (hl : l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)) :
    (inverseSyllables g l).IsChain
      (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  induction l generalizing g with
  | nil => simp [inverseSyllables]
  | cons a l ih =>
    rcases a with ⟨u, y⟩
    rw [inverseSyllables]
    refine (ih y hl.tail).append (List.isChain_singleton _) ?_
    intro p hp q hq
    simp only [List.head?_cons, Option.mem_some_iff] at hq
    subst q
    cases l with
    | nil => simp [inverseSyllables] at hp
    | cons b l =>
      rcases b with ⟨v, z⟩
      simp only [getLast?_inverseSyllables_cons, Option.mem_some_iff] at hp
      subst p
      change y⁻¹ ∈ toSubgroup A B (-v) → -v = -u
      intro hy
      by_cases heq : u = v
      · rw [heq]
      · have hneg := neg_eq_of_ne_units heq
        rw [hneg, inv_mem_iff] at hy
        exact (heq ((List.isChain_cons_cons.mp hl).1 hy)).elim

/-- The reduced expression for the inverse, with the opposite signs in reverse order. -/
def ReducedWord.inverse (w : ReducedWord G A B) : ReducedWord G A B :=
  ⟨(endCoefficient w.head w.toList)⁻¹, inverseSyllables w.head w.toList,
    inverseSyllables_chain w.head w.chain⟩

@[simp] theorem prod_inverse (φ : A ≃* B) (w : ReducedWord G A B) :
    (ReducedWord.inverse w).prod φ = (w.prod φ)⁻¹ := by
  simpa only [prod_eq_head_mul_syllableProduct, ReducedWord.inverse] using
    inverseSyllables_prod φ w.head w.toList

/-- Inversion of a pair reverses its order and inverts its double coset. -/
def invertPairClass (p : PairClass G) : PairClass G :=
  (-p.2.1, -p.1, p.2.2⁻¹)

theorem invertPairClass_pairClass (u v : ℤˣ) (g y z : G) :
    invertPairClass (pairClass A B (u, y) (v, z)) =
      pairClass A B (-v, y⁻¹) (-u, g⁻¹) := by
  simp only [invertPairClass, pairClass, doubleCoset, mul_inv_rev, mul_assoc, inv_coe_set,
    Set.inv_singleton, neg_neg]

theorem pairClasses_inverseSyllables (g : G) (l : List (Syllable G)) :
    pairClasses A B (inverseSyllables g l) =
      ((pairClasses A B l).map invertPairClass).reverse := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨u, y⟩
    cases l with
    | nil => rfl
    | cons b l =>
      rcases b with ⟨v, z⟩
      rw [inverseSyllables, pairClasses_append_singleton, ih y]
      simp only [getLast?_inverseSyllables_cons, Option.map_some, Option.toList_some,
        pairClasses, List.map_cons, List.reverse_cons]
      rw [invertPairClass_pairClass]

end Undec.HNN
