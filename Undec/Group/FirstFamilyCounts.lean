module

public import Undec.Group.SplitQuasimorphism
public import Mathlib.Data.ZMod.Basic

/-! The syllable counts and test group elements of Section 5.1. -/

@[expose] public section

namespace Undec.FirstFamily

open BinaryCoproduct

universe u

private def zeroCount (G : Type u) [Group G] : Quasimorphism G :=
  ⟨fun _ => 0, 0, le_rfl, fun _ _ => by simp⟩

private theorem zeroCount_antisymmetric (G : Type u) [Group G] :
    Quasimorphism.Antisymmetric (zeroCount G) := by intro x; simp [zeroCount]

private def signValue (x : ℤ) : ℝ := Int.sign x

private theorem abs_signValue_le (x : ℤ) : |signValue x| ≤ 1 := by
  rcases lt_trichotomy x 0 with negative | rfl | positive
  · norm_num [signValue, Int.sign_eq_neg_one_of_neg negative]
  · norm_num [signValue]
  · norm_num [signValue, Int.sign_eq_one_of_pos positive]

private theorem signValue_defect (a b : ℤ) : |signValue (a + b) - signValue a - signValue b| ≤ 1 := by
  have value := abs_signValue_le (a + b)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · norm_num [signValue, Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb,
        Int.sign_eq_neg_one_of_neg (add_neg ha hb)]
    · simp [signValue]
    · have ea : signValue a = -1 := by norm_num [signValue, Int.sign_eq_neg_one_of_neg ha]
      have eb : signValue b = 1 := by norm_num [signValue, Int.sign_eq_one_of_pos hb]
      rw [ea, eb, show signValue (a + b) - -1 - 1 = signValue (a + b) by ring]
      exact value
  · simp [signValue]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have ea : signValue a = 1 := by norm_num [signValue, Int.sign_eq_one_of_pos ha]
      have eb : signValue b = -1 := by norm_num [signValue, Int.sign_eq_neg_one_of_neg hb]
      rw [ea, eb, show signValue (a + b) - 1 - -1 = signValue (a + b) by ring]
      exact value
    · simp [signValue]
    · norm_num [signValue, Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hb,
        Int.sign_eq_one_of_pos (add_pos ha hb)]

private def signCount : Quasimorphism (Multiplicative ℤ) where
  toFun z := signValue z.toAdd
  defectBound := 1
  defectBound_nonneg := zero_le_one
  defect_le a b := signValue_defect a.toAdd b.toAdd

private theorem signCount_antisymmetric : Quasimorphism.Antisymmetric signCount := by
  intro z
  change (Int.sign (-z.toAdd) : ℝ) = -(Int.sign z.toAdd : ℝ)
  rw [Int.sign_neg, Int.cast_neg]

/-- The free extension by the infinite cyclic factor. -/
abbrev FreeExtension (G : Type) [Group G] := BinaryCoproduct.Product G (Multiplicative ℤ)

/-- The positive generator of the new cyclic factor. -/
def freeLetter (G : Type) [Group G] : FreeExtension G := right (Multiplicative.ofAdd (1 : ℤ))

/-- The signed syllable count on the infinite cyclic factor, with defect at most one. -/
@[no_expose] noncomputable def syllableCount (G : Type) [Group G] : Quasimorphism (FreeExtension G) :=
  splitQuasimorphism (zeroCount G) signCount (zeroCount_antisymmetric G) signCount_antisymmetric

theorem syllableCount_defectBound (G : Type) [Group G] : (syllableCount G).defectBound = 1 := by
  unfold syllableCount
  simp only [splitQuasimorphism_defectBound]
  change max (0 : ℝ) 1 = 1
  simp

theorem syllableCount_antisymmetric (G : Type) [Group G] : Quasimorphism.Antisymmetric (syllableCount G) :=
  splitQuasimorphism_antisymmetric _ _ (zeroCount_antisymmetric G) signCount_antisymmetric

theorem syllableCount_apply_reduced {G : Type} [Group G]
    {word : List (G ⊕ Multiplicative ℤ)} (h : IsReduced word) :
    syllableCount G (product word) = (word.map (Sum.elim (fun _ => 0) (fun a => (Int.sign a.toAdd : ℝ)))).sum :=
  splitQuasimorphism_apply_reduced _ _ (zeroCount_antisymmetric G) signCount_antisymmetric h

/-- The homogeneous count used in the first family. -/
noncomputable def homogeneousSyllableCount (G : Type) [Group G] : Quasimorphism (FreeExtension G) :=
  (syllableCount G).homogenize (syllableCount_antisymmetric G)

theorem homogeneousSyllableCount_defectBound (G : Type) [Group G] :
    (homogeneousSyllableCount G).defectBound = 2 := by
  rw [homogeneousSyllableCount, Quasimorphism.homogenize_defectBound, syllableCount_defectBound, mul_one]

theorem homogeneousSyllableCount_homogeneous (G : Type) [Group G] :
    Quasimorphism.Homogeneous (homogeneousSyllableCount G) :=
  (syllableCount G).homogenize_homogeneous (syllableCount_antisymmetric G)

variable {G : Type} [Group G]

/-- The group element represented by `w a w a w a⁻²`. -/
def testElement (w : G) : FreeExtension G :=
  left w * freeLetter G * left w * freeLetter G * left w * (freeLetter G)⁻¹ ^ 2

theorem testElement_one : testElement (1 : G) = 1 := by
  simp only [testElement, map_one, one_mul, mul_one, pow_two]
  group

private def testSyllables (w : G) : List (G ⊕ Multiplicative ℤ) :=
  let a := Sum.inr (Multiplicative.ofAdd (1 : ℤ))
  [.inl w, a, .inl w, a, .inl w, .inr (Multiplicative.ofAdd (-2 : ℤ))]

private theorem testSyllables_read (w : G) : product (testSyllables w) = testElement w := by
  have inverseSquare : (freeLetter G)⁻¹ ^ 2 = right (Multiplicative.ofAdd (-2 : ℤ)) := by
    unfold freeLetter
    rw [← map_inv, ← map_pow]
    rfl
  rw [testElement, inverseSquare]
  simp only [testSyllables, product_cons, syllable_left, syllable_right, freeLetter, product_nil,
    mul_one, mul_assoc]

/-- The homogeneous syllable count is one on the test word of a nontrivial element. -/
theorem testElement_count (w : G) (nontrivial : w ≠ 1) : homogeneousSyllableCount G (testElement w) = 1 := by
  have a : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by decide
  have normal : IsReduced (testSyllables w) := by
    simp [testSyllables, BinaryCoproduct.IsReduced, List.isChain_cons_cons, BinaryCoproduct.Nontrivial,
      side, nontrivial, a]
  have seam : ∀ x ∈ (testSyllables w).getLast?, ∀ y ∈ (testSyllables w).head?, side x ≠ side y := by
    simp [testSyllables, side]
  rw [← testSyllables_read]
  have count := splitQuasimorphism_homogenize_apply_cyclic (zeroCount G) signCount
    (zeroCount_antisymmetric G) signCount_antisymmetric normal seam
  change homogeneousSyllableCount G (product (testSyllables w)) = _ at count
  rw [count]
  have positive : Int.sign 1 = 1 := Int.sign_eq_one_of_pos (by decide)
  have negative : Int.sign (-2) = -1 := Int.sign_eq_neg_one_of_neg (by decide)
  norm_num [splitSyllableSum, testSyllables, zeroCount, signCount, signValue, positive, negative]

/-- The cyclic factor of order three, written multiplicatively. -/
abbrev OrderThree := Multiplicative (ZMod 3)

/-- The positive generator of the cyclic factor of order three. -/
def orderThreeLetter : OrderThree := Multiplicative.ofAdd 1

private theorem orderThree_cases (a : OrderThree) : a = 1 ∨ a = orderThreeLetter ∨ a = orderThreeLetter⁻¹ := by
  let e := ZMod.finEquiv 3
  obtain ⟨i, hi⟩ := e.surjective a.toAdd
  have eq : a = Multiplicative.ofAdd (e i) := congrArg Multiplicative.ofAdd hi.symm
  rw [eq]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def orderThreeValue (a : OrderThree) : ℝ :=
  if a = orderThreeLetter then 1 else if a = orderThreeLetter⁻¹ then -1 else 0

private theorem abs_orderThreeValue_le (a : OrderThree) : |orderThreeValue a| ≤ 1 := by
  unfold orderThreeValue
  split_ifs <;> norm_num

private theorem orderThree_ne_one : orderThreeLetter ≠ 1 := by decide
private theorem orderThree_inv_ne : orderThreeLetter⁻¹ ≠ orderThreeLetter := by decide

private theorem orderThreeValue_antisymmetric : Quasimorphism.Antisymmetric orderThreeValue := by
  intro a
  rcases orderThree_cases a with rfl | rfl | rfl
  · have hn : (1 : OrderThree) ≠ orderThreeLetter⁻¹ := by decide
    simp [orderThreeValue, orderThree_ne_one.symm, hn]
  · simp [orderThreeValue, orderThree_inv_ne]
  · simp [orderThreeValue, orderThree_inv_ne]

private def orderThreeFactorCount : Quasimorphism OrderThree where
  toFun := orderThreeValue
  defectBound := 3
  defectBound_nonneg := by norm_num
  defect_le a b := by
    have x := abs_le.mp (abs_orderThreeValue_le a)
    have y := abs_le.mp (abs_orderThreeValue_le b)
    have xy := abs_le.mp (abs_orderThreeValue_le (a * b))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem orderThreeFactorCount_antisymmetric : Quasimorphism.Antisymmetric orderThreeFactorCount :=
  orderThreeValue_antisymmetric

/-- The split count of positive minus negative syllables in the order-three factor. -/
@[no_expose] noncomputable def orderThreeCount (G : Type) [Group G] : Quasimorphism (Product G OrderThree) :=
  splitQuasimorphism (zeroCount G) orderThreeFactorCount (zeroCount_antisymmetric G) orderThreeFactorCount_antisymmetric

theorem orderThreeCount_defectBound (G : Type) [Group G] : (orderThreeCount G).defectBound = 3 := by
  unfold orderThreeCount
  simp only [splitQuasimorphism_defectBound]
  change max (0 : ℝ) 3 = 3
  simp

theorem orderThreeCount_antisymmetric (G : Type) [Group G] : Quasimorphism.Antisymmetric (orderThreeCount G) :=
  splitQuasimorphism_antisymmetric _ _ (zeroCount_antisymmetric G) orderThreeFactorCount_antisymmetric

theorem orderThreeCount_apply_reduced (G : Type) [Group G]
    {word : List (G ⊕ OrderThree)} (h : IsReduced word) :
    orderThreeCount G (product word) = (word.map (Sum.elim (fun _ => 0)
      fun a => if a = orderThreeLetter then 1 else if a = orderThreeLetter⁻¹ then -1 else 0)).sum :=
  splitQuasimorphism_apply_reduced _ _ (zeroCount_antisymmetric G) orderThreeFactorCount_antisymmetric h

/-- The homogeneous count for the order-three factor. -/
noncomputable def homogeneousOrderThreeCount (G : Type) [Group G] : Quasimorphism (Product G OrderThree) :=
  (orderThreeCount G).homogenize (orderThreeCount_antisymmetric G)

theorem homogeneousOrderThreeCount_defectBound (G : Type) [Group G] :
    (homogeneousOrderThreeCount G).defectBound = 6 := by
  rw [homogeneousOrderThreeCount, Quasimorphism.homogenize_defectBound, orderThreeCount_defectBound]
  norm_num

/-- The homogenized order-three count on `(h s)^k` is exactly `k`. -/
theorem orderThreeCount_test (h : G) (nontrivial : h ≠ 1) (k : ℕ) :
    homogeneousOrderThreeCount G ((left h * right orderThreeLetter) ^ k) = k := by
  let word : List (G ⊕ OrderThree) := [.inl h, .inr orderThreeLetter]
  have normal : IsReduced word := by
    simp [word, BinaryCoproduct.IsReduced, List.isChain_cons_cons, BinaryCoproduct.Nontrivial,
      side, nontrivial, orderThree_ne_one]
  have seam : ∀ x ∈ word.getLast?, ∀ y ∈ word.head?, side x ≠ side y := by simp [word, side]
  have reads : product word = left h * right orderThreeLetter := by simp [word]
  have count := splitQuasimorphism_homogenize_apply_cyclic (zeroCount G) orderThreeFactorCount
    (zeroCount_antisymmetric G) orderThreeFactorCount_antisymmetric normal seam
  change homogeneousOrderThreeCount G (product word) = _ at count
  have one : homogeneousOrderThreeCount G (left h * right orderThreeLetter) = 1 := by
    rw [← reads, count]
    simp [splitSyllableSum, word, zeroCount, orderThreeFactorCount, orderThreeValue]
  have homogeneous := (orderThreeCount G).homogenize_homogeneous (orderThreeCount_antisymmetric G)
  change Quasimorphism.Homogeneous (homogeneousOrderThreeCount G) at homogeneous
  rw [homogeneous.map_pow, one, mul_one]

end Undec.FirstFamily
