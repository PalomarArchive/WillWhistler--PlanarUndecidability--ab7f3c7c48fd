module

public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.DoubleCoset

/-! The signs and double cosets of a reduced expression in an HNN extension.

We index letters by their exponent on Mathlib's stable letter `t`. The stable
letter in Section 7.1 of the paper is `t⁻¹`, so its signs are the negatives of
the exponents used here.
-/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup toSubgroupEquiv)
open DoubleCoset (doubleCoset)

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- A base group element following a signed occurrence of the stable letter. -/
abbrev Syllable (G : Type*) := ℤˣ × G

/-- The two exponents of a pair and the double coset of its middle coefficient. -/
abbrev PairClass (G : Type*) := ℤˣ × ℤˣ × Set G

/-- Reduced expressions use Mathlib's head and ordered list of syllables. -/
abbrev ReducedWord (G : Type*) [Group G] (A B : Subgroup G) :=
  HNNExtension.NormalWord.ReducedWord G A B

/-- The signed stable letter with the HNN isomorphism fixed. -/
def stablePower (φ : A ≃* B) (u : ℤˣ) : HNNExtension G A B φ :=
  t ^ (u : ℤ)

/-- Move a base coefficient from before a stable letter to after it. -/
theorem of_mul_stablePower (φ : A ≃* B) (u : ℤˣ) (x : toSubgroup A B (-u)) :
    of (x : G) * stablePower φ u =
      stablePower φ u * of (toSubgroupEquiv φ (-u) x : G) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [show stablePower φ 1 = t from by simp [stablePower]]
    change of (x : G) * t = t * of (φ.symm x : G)
    exact HNNExtension.of_mul_t x
  · rw [show stablePower φ (-1) = t⁻¹ from by simp [stablePower]]
    change of (x : G) * t⁻¹ = t⁻¹ * of (φ x : G)
    exact HNNExtension.of_mul_inv_t x

/-- The factor between `t^u` and `t^v` belongs to the class `Mᵤ y M₋ᵥ`. -/
def pairClass (A B : Subgroup G) (a b : Syllable G) : PairClass G :=
  (a.1, b.1, doubleCoset a.2 (toSubgroup A B a.1) (toSubgroup A B (-b.1)))

/-- The internal pairs in their order of occurrence. -/
def pairClasses (A B : Subgroup G) : List (Syllable G) → List (PairClass G)
  | a :: b :: rest => pairClass A B a b :: pairClasses A B (b :: rest)
  | _ => []

theorem pairClasses_append_singleton (A B : Subgroup G) (l : List (Syllable G))
    (a : Syllable G) :
    pairClasses A B (l ++ [a]) =
      pairClasses A B l ++ (l.getLast?.map fun b => pairClass A B b a).toList := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l =>
      simp only [List.cons_append, pairClasses, List.getLast?_cons_cons]
      simpa only [List.cons_append] using congrArg (List.cons (pairClass A B b c)) ih

private theorem pairClasses_eq_of_prod_eq_aux (φ : A ≃* B)
    (l r : List (Syllable G)) (g h : G)
    (hl : l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1))
    (hr : r.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1))
    (hp : (⟨g, l, hl⟩ : ReducedWord G A B).prod φ =
      (⟨h, r, hr⟩ : ReducedWord G A B).prod φ) :
    pairClasses A B l = pairClasses A B r := by
  induction l generalizing r g h with
  | nil =>
    have hsign := (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hp).1
    cases r <;> simp_all [pairClasses]
  | cons left l ih =>
    cases r with
    | nil =>
      have hsign := (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hp).1
      simp at hsign
    | cons right r =>
      rcases left with ⟨u, y⟩
      rcases right with ⟨v, z⟩
      have hdata := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hp.symm
      have hsign : v = u ∧ r.map Prod.fst = l.map Prod.fst := by
        simpa using hdata.1
      obtain ⟨hv, hsign⟩ := hsign
      subst v
      let a : toSubgroup A B (-u) := ⟨h⁻¹ * g, hdata.2 u (by simp)⟩
      let b : G := toSubgroupEquiv φ (-u) a
      have hb : b ∈ toSubgroup A B u := by
        simpa [b] using (toSubgroupEquiv φ (-u) a).property
      have hg : g = h * (a : G) := by simp [a]
      let l' : ReducedWord G A B := ⟨b * y, l, (List.isChain_cons.mp hl).2⟩
      let r' : ReducedWord G A B := ⟨z, r, (List.isChain_cons.mp hr).2⟩
      have hp' : l'.prod φ = r'.prod φ := by
        apply mul_left_cancel (a := of h * stablePower φ u)
        calc
          (of h * stablePower φ u) * l'.prod φ =
              (⟨g, (u, y) :: l, hl⟩ : ReducedWord G A B).prod φ := by
            simp only [l', HNNExtension.NormalWord.ReducedWord.prod, List.map_cons,
              List.prod_cons, hg, map_mul, stablePower, mul_assoc]
            have hmove : (of (a : G) : HNNExtension G A B φ) * t ^ (u : ℤ) =
                t ^ (u : ℤ) * of b := of_mul_stablePower φ u a
            rw [← mul_assoc (of (a : G)), hmove, mul_assoc]
          _ = (⟨h, (u, z) :: r, hr⟩ : ReducedWord G A B).prod φ := hp
          _ = (of h * stablePower φ u) * r'.prod φ := by
            simp [r', stablePower, HNNExtension.NormalWord.ReducedWord.prod, mul_assoc]
      have htail := ih r (b * y) z l'.chain r'.chain hp'
      cases l with
      | nil =>
        cases r with
        | nil => rfl
        | cons p rs => simp at hsign
      | cons p ls =>
        cases r with
        | nil => simp at hsign
        | cons q rs =>
          have hnext : p.1 = q.1 := by
            exact (List.cons.inj hsign).1.symm
          have hclose :=
            (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hp').2 p.1
              (by simp [l'])
          have hright : (b * y)⁻¹ * z ∈ toSubgroup A B (-p.1) := hclose
          have hclass :
              doubleCoset z (toSubgroup A B u) (toSubgroup A B (-p.1)) =
                doubleCoset y (toSubgroup A B u) (toSubgroup A B (-p.1)) :=
            DoubleCoset.doubleCoset_eq_of_mem
              (DoubleCoset.mem_doubleCoset.mpr
                ⟨b, hb, (b * y)⁻¹ * z, hright, by simp [mul_assoc]⟩)
          rcases p with ⟨v, p⟩
          rcases q with ⟨s, q⟩
          dsimp at hnext
          subst s
          simp only [pairClasses, pairClass, hclass, htail]

/-- The signs, the coset of the head, and all internal double cosets are
independent of the reduced expression representing an element. -/
theorem signs_and_classes (φ : A ≃* B) {w w' : ReducedWord G A B}
    (h : w.prod φ = w'.prod φ) :
    w.toList.map Prod.fst = w'.toList.map Prod.fst ∧
    (∀ u ∈ w.toList.head?.map Prod.fst, w.head⁻¹ * w'.head ∈ toSubgroup A B (-u)) ∧
    pairClasses A B w.toList = pairClasses A B w'.toList := by
  obtain ⟨hsigns, hhead⟩ := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ h
  exact ⟨hsigns, hhead, pairClasses_eq_of_prod_eq_aux φ _ _ _ _ w.chain w'.chain h⟩

/-- The sign list determines the number of stable letters. -/
theorem length_eq_of_prod_eq (φ : A ≃* B) {w w' : ReducedWord G A B}
    (h : w.prod φ = w'.prod φ) : w.toList.length = w'.toList.length := by
  simpa only [List.length_map] using congrArg List.length (signs_and_classes φ h).1

end Undec.HNN
