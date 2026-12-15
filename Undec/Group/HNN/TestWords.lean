module

public import Undec.Group.HNN.Counts

/-! The two test words and the exact counts of their positive powers. -/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup)
open DoubleCoset (doubleCoset mem_doubleCoset)
open scoped Pointwise

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- The identity belongs to the double coset of a coefficient exactly when
the coefficient is a product from the two subgroups. -/
theorem one_mem_doubleCoset_iff (M N : Subgroup G) (x : G) :
    (1 : G) ∈ doubleCoset x M N ↔ x ∈ (M : Set G) * (N : Set G) := by
  rw [mem_doubleCoset]
  constructor
  · rintro ⟨m, hm, n, hn, heq⟩
    refine Set.mem_mul.mpr ⟨m⁻¹, M.inv_mem hm, n⁻¹, N.inv_mem hn, ?_⟩
    calc
      m⁻¹ * n⁻¹ = m⁻¹ * (1 : G) * n⁻¹ := by simp
      _ = x := by rw [heq]; group
  · intro h
    obtain ⟨m, hm, n, hn, rfl⟩ := Set.mem_mul.mp h
    exact ⟨m⁻¹, M.inv_mem hm, n⁻¹, N.inv_mem hn, by simp [← mul_assoc]⟩

/-- Syllables of the pair-count test word with final coefficient `last`. -/
protected def pairBlock (w last : G) : List (Syllable G) :=
  [(-1, w), (-1, w), (1, 1), (1, last)]

/-- Syllables of the window-count test word with final coefficient `last`. -/
protected def windowBlock (w last : G) : List (Syllable G) :=
  [(-1, w), (-1, 1), (-1, w), (1, w), (1, 1), (1, last)]

open Undec.HNN (pairBlock windowBlock)

/-- The test word `w a w a w a⁻²`, with `a = t⁻¹`. -/
def pairTestWord (φ : A ≃* B) (w : G) : HNNExtension G A B φ :=
  of w * syllableProduct φ (pairBlock w 1)

/-- The test word `w a w a² w a⁻¹ w a⁻²`, with `a = t⁻¹`. -/
def windowTestWord (φ : A ≃* B) (w : G) : HNNExtension G A B φ :=
  of w * syllableProduct φ (windowBlock w 1)

theorem pairTestWord_eq (φ : A ≃* B) (w : G) :
    pairTestWord φ w = of w * t⁻¹ * of w * t⁻¹ * of w * t ^ 2 := by
  simp [pairTestWord, pairBlock, stablePower, pow_two, mul_assoc]

theorem windowTestWord_eq (φ : A ≃* B) (w : G) :
    windowTestWord φ w = of w * t⁻¹ * of w * t⁻¹ ^ 2 * of w * t * of w * t ^ 2 := by
  simp [windowTestWord, windowBlock, stablePower, pow_two, mul_assoc]

/-- The cube in the examples after the definitions in Section 7.1. -/
theorem counts_inverse_stable_cube (φ : A ≃* B) :
    pairCount φ (t⁻¹ ^ 3) = -2 ∧ windowCount φ (t⁻¹ ^ 3) = 0 := by
  classical
  let v : ReducedWord G A B := ⟨1, [(-1, 1), (-1, 1), (-1, 1)], by simp [List.isChain_cons_cons]⟩
  have hv : v.prod φ = t⁻¹ ^ 3 := by
    simp [prod_eq_head_mul_syllableProduct, v, stablePower, pow_succ, mul_assoc]
  have h : (1 : G) ∈ doubleCoset 1 B A := DoubleCoset.mem_doubleCoset_self B A 1
  rw [← hv, pairCount_prod, windowCount_prod]
  simp [v, pairClasses, pairClass, pairTotal, windowTotal, adjacentSum, PairClass.pairWeight,
    PairClass.windowWeight, PairClass.trivialIndicator, PairClass.turnIndicator, PairClass.IsTrivial, h]

/-- The examples with a turn next to one trivial pair. -/
theorem windowCount_one_turn (φ : A ≃* B) (y : G) (hy : y ∉ B) :
    windowCount φ (t⁻¹ ^ 2 * of y * t) = 1 ∧ windowCount φ (t⁻¹ * of y * t ^ 2) = -1 := by
  classical
  let l : ReducedWord G A B := ⟨1, [(-1, 1), (-1, y), (1, 1)], by simp [List.isChain_cons_cons, hy]⟩
  let r : ReducedWord G A B := ⟨1, [(-1, y), (1, 1), (1, 1)], by simp [List.isChain_cons_cons, hy]⟩
  have hl : l.prod φ = t⁻¹ ^ 2 * of y * t := by
    simp [prod_eq_head_mul_syllableProduct, l, stablePower, pow_two, mul_assoc]
  have hr : r.prod φ = t⁻¹ * of y * t ^ 2 := by
    simp [prod_eq_head_mul_syllableProduct, r, stablePower, pow_two, mul_assoc]
  have hb : (1 : G) ∈ doubleCoset 1 B A := DoubleCoset.mem_doubleCoset_self B A 1
  have ha : (1 : G) ∈ doubleCoset 1 A B := DoubleCoset.mem_doubleCoset_self A B 1
  rw [← hl, ← hr, windowCount_prod, windowCount_prod]
  simp [l, r, pairClasses, pairClass, windowTotal, adjacentSum, PairClass.windowWeight,
    PairClass.trivialIndicator, PairClass.turnIndicator, PairClass.IsTrivial, hb, ha]

theorem pairTestWord_one (φ : A ≃* B) : pairTestWord φ 1 = 1 := by
  simp [pairTestWord, pairBlock, stablePower]

theorem windowTestWord_one (φ : A ≃* B) : windowTestWord φ 1 = 1 := by
  simp only [windowTestWord, windowBlock, syllableProduct_cons, syllableProduct_nil, stablePower,
    Units.val_neg, Units.val_one, zpow_one, zpow_neg_one, map_one, mul_one, one_mul]
  group

private def periods (block : G → List (Syllable G)) (w : G) : ℕ → List (Syllable G)
  | 0 => block 1
  | n + 1 => block w ++ periods block w n

private theorem head?_periods (block : G → List (Syllable G)) (w : G)
    {a : Syllable G} (hhead : ∀ y, (block y).head? = some a) (n : ℕ) :
    (periods block w n).head? = some a := by
  cases n <;> simp [periods, hhead, List.head?_append]

private theorem periods_chain {R : Syllable G → Syllable G → Prop}
    (block : G → List (Syllable G)) (w : G) {a b : Syllable G}
    (hhead : ∀ y, (block y).head? = some a) (hlast : (block w).getLast? = some b)
    (hblock : ∀ y, (block y).IsChain R) (hjoin : R b a) (n : ℕ) :
    (periods block w n).IsChain R := by
  induction n with
  | zero => exact hblock 1
  | succ n ih =>
    refine (hblock w).append ih ?_
    intro x hx y hy
    rw [hlast, Option.mem_some_iff] at hx
    rw [head?_periods block w hhead n, Option.mem_some_iff] at hy
    simpa [hx, hy] using hjoin

private theorem syllableProduct_periods (φ : A ≃* B) (block : G → List (Syllable G)) (w : G)
    (hprod : syllableProduct φ (block w) = syllableProduct φ (block 1) * of w) (n : ℕ) :
    of w * syllableProduct φ (periods block w n) =
      (of w * syllableProduct φ (block 1)) ^ (n + 1) := by
  induction n with
  | zero => simp [periods]
  | succ n ih =>
    rw [periods, syllableProduct_append, hprod, pow_succ', ← ih]
    simp only [mul_assoc]

private theorem pairBlock_chain (w y : G) (hw : w ∉ B) :
    (pairBlock w y).IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  simp [pairBlock, List.isChain_cons_cons, hw]

private theorem windowBlock_chain (w y : G) (hw : w ∉ B) :
    (windowBlock w y).IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  simp [windowBlock, List.isChain_cons_cons, hw]

private theorem pairTest_chain (w : G) (ha : w ∉ A) (hb : w ∉ B) (n : ℕ) :
    (periods (pairBlock w) w n).IsChain
      (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  exact periods_chain (pairBlock w) w (a := (-1, w)) (b := (1, w))
    (fun _ => rfl) rfl (fun y => pairBlock_chain w y hb) (by simp [ha]) n

private theorem windowTest_chain (w : G) (ha : w ∉ A) (hb : w ∉ B) (n : ℕ) :
    (periods (windowBlock w) w n).IsChain
      (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  exact periods_chain (windowBlock w) w (a := (-1, w)) (b := (1, w))
    (fun _ => rfl) rfl (fun y => windowBlock_chain w y hb) (by simp [ha]) n

private theorem pairTotal_pairTest_periods (w : G) (hw : w ∉ (B : Set G) * (A : Set G)) (n : ℕ) :
    pairTotal (pairClasses A B (periods (pairBlock w) w n)) = (n : ℤ) + 1 := by
  classical
  have hnot := (one_mem_doubleCoset_iff B A w).not.mpr hw
  have hone : (1 : G) ∈ doubleCoset 1 A B := DoubleCoset.mem_doubleCoset_self A B 1
  induction n with
  | zero =>
    simp [periods, pairBlock, pairClasses, pairClass, pairTotal, PairClass.pairWeight,
      PairClass.trivialIndicator, PairClass.IsTrivial, hnot, hone]
  | succ n ih =>
    have ⟨l, hl⟩ : ∃ l, periods (pairBlock w) w n = (-1, w) :: l := by
      cases n <;> exact ⟨_, rfl⟩
    rw [periods, hl]
    rw [hl] at ih
    unfold pairTotal at ih
    simp [pairBlock, pairClasses, pairClass, pairTotal, PairClass.pairWeight,
      PairClass.trivialIndicator, PairClass.IsTrivial, hnot, hone, ih, add_comm]

private theorem windowTotal_windowTest_periods (w : G)
    (hba : w ∉ (B : Set G) * (A : Set G)) (hab : w ∉ (A : Set G) * (B : Set G)) (n : ℕ) :
    windowTotal (pairClasses A B (periods (windowBlock w) w n)) = 2 * (n : ℤ) + 1 := by
  classical
  have hnba := (one_mem_doubleCoset_iff B A w).not.mpr hba
  have hnab := (one_mem_doubleCoset_iff A B w).not.mpr hab
  have honab : (1 : G) ∈ doubleCoset 1 A B := DoubleCoset.mem_doubleCoset_self A B 1
  have honba : (1 : G) ∈ doubleCoset 1 B A := DoubleCoset.mem_doubleCoset_self B A 1
  induction n with
  | zero =>
    simp [periods, windowBlock, pairClasses, pairClass, windowTotal, adjacentSum,
      PairClass.windowWeight, PairClass.trivialIndicator, PairClass.turnIndicator,
      PairClass.IsTrivial, hnba, hnab, honab, honba]
  | succ n ih =>
    have ⟨l, hl⟩ : ∃ l, periods (windowBlock w) w n = (-1, w) :: (-1, 1) :: l := by
      cases n <;> exact ⟨_, rfl⟩
    rw [periods, hl]
    rw [hl] at ih
    simp only [windowTotal, pairClasses, pairClass, HNNExtension.toSubgroup_neg_one,
      neg_neg, HNNExtension.toSubgroup_one] at ih
    simp [windowBlock, pairClasses, pairClass, windowTotal, adjacentSum,
      PairClass.windowWeight, PairClass.trivialIndicator, PairClass.turnIndicator,
      PairClass.IsTrivial, hnba, hnab, honab, honba, ih, mul_add]
    omega

private theorem notMem_left_right (w : G)
    (h : w ∉ (B : Set G) * (A : Set G)) : w ∉ A ∧ w ∉ B :=
  ⟨fun ha => h (Set.mem_mul.mpr ⟨1, B.one_mem, w, ha, one_mul w⟩),
    fun hb => h (Set.mem_mul.mpr ⟨w, hb, 1, A.one_mem, mul_one w⟩)⟩

/-- The raw pair count of the `(n+1)`th power is exactly `n+1`. -/
theorem pairCount_pairTestWord_pow (φ : A ≃* B) (w : G)
    (h : w ∉ (B : Set G) * (A : Set G)) (n : ℕ) :
    pairCount φ (pairTestWord φ w ^ (n + 1)) = (n : ℤ) + 1 := by
  obtain ⟨ha, hb⟩ := notMem_left_right w h
  let r : ReducedWord G A B :=
    ⟨w, periods (pairBlock w) w n, pairTest_chain w ha hb n⟩
  have hprod :
      syllableProduct φ (pairBlock w w) = syllableProduct φ (pairBlock w 1) * of w := by
    simp [pairBlock, mul_assoc]
  have hr : r.prod φ = pairTestWord φ w ^ (n + 1) :=
    syllableProduct_periods φ (pairBlock w) w hprod n
  rw [← hr, pairCount_prod]
  exact pairTotal_pairTest_periods w h n

/-- The raw window count of the `(n+1)`th power is exactly `2n+1`. -/
theorem windowCount_windowTestWord_pow (φ : A ≃* B) (w : G)
    (hba : w ∉ (B : Set G) * (A : Set G)) (hab : w ∉ (A : Set G) * (B : Set G)) (n : ℕ) :
    windowCount φ (windowTestWord φ w ^ (n + 1)) = 2 * (n : ℤ) + 1 := by
  obtain ⟨ha, hb⟩ := notMem_left_right w hba
  let r : ReducedWord G A B :=
    ⟨w, periods (windowBlock w) w n, windowTest_chain w ha hb n⟩
  have hprod :
      syllableProduct φ (windowBlock w w) = syllableProduct φ (windowBlock w 1) * of w := by
    simp [windowBlock, mul_assoc]
  have hr : r.prod φ = windowTestWord φ w ^ (n + 1) :=
    syllableProduct_periods φ (windowBlock w) w hprod n
  rw [← hr, windowCount_prod]
  exact windowTotal_windowTest_periods w hba hab n

/-- A nonidentity element of the separated subgroup lies outside both possible
products of the associated subgroups. -/
theorem separated_mem_notMem_products {C : Subgroup G}
    (hsep : ∀ x ∈ C, x ∈ (B : Set G) * (A : Set G) → x = 1)
    {w : G} (hw : w ∈ C) (hn : w ≠ 1) :
    w ∉ (B : Set G) * (A : Set G) ∧ w ∉ (A : Set G) * (B : Set G) := by
  refine ⟨fun h => hn (hsep w hw h), ?_⟩
  intro h
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
  have hinv : (a * b)⁻¹ ∈ (B : Set G) * (A : Set G) :=
    Set.mem_mul.mpr ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, (mul_inv_rev _ _).symm⟩
  exact hn (inv_eq_one.mp (hsep _ (C.inv_mem hw) hinv))

end Undec.HNN
