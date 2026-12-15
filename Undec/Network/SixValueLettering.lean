module

public import Undec.Medial.LoopReading
public import Undec.Network.Tameness

/-! The character basis of three disjoint two-element blocks. -/

@[expose] public section

namespace Undec.SixValues

open scoped BigOperators

/-- Number the two coordinates of each block consecutively. -/
def position : Fin 3 × Bool ≃ Fin 6 :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def block (a : Fin 6) : Fin 3 := (position.symm a).1

def odd (a : Fin 6) : Bool := (position.symm a).2

/-- The nontrivial character of a block. -/
def activeLetter (i : Fin 3) : Fin 6 := position (i, true)

@[simp] theorem block_position (i : Fin 3) (b : Bool) : block (position (i, b)) = i := by
  simp [block]

@[simp] theorem odd_position (i : Fin 3) (b : Bool) : odd (position (i, b)) = b := by
  simp [odd]

/-- A character vanishes outside its block and has values `1, (-1)^a` inside it. -/
def letter (K : Type) [Ring K] (a x : Fin 6) : K :=
  if block a = block x then if odd a && odd x then -1 else 1 else 0

theorem letter_map {K E : Type} [Ring K] [Ring E] (f : K →+* E) (a x : Fin 6) :
    f (letter K a x) = letter E a x := by
  unfold letter
  split_ifs <;> simp

theorem letter_sum (K : Type) [Ring K] (a : Fin 6) :
    (∑ x, letter K a x) = if odd a then 0 else 2 := by
  rw [← Equiv.sum_comp position (letter K a), Fintype.sum_prod_type]
  simp only [letter, block_position, odd_position]
  rw [Finset.sum_eq_single (block a)]
  · cases odd a <;> simp [one_add_one_eq_two]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem letter_pair (K : Type) [Ring K] (a b : Fin 6) :
    (∑ x, letter K a x * letter K b x) = if a = b then 2 else 0 := by
  have eq : a = b ↔ block a = block b ∧ odd a = odd b := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, k⟩
      exact position.symm.injective (Prod.ext h k)
  rw [← Equiv.sum_comp position (fun x => letter K a x * letter K b x), Fintype.sum_prod_type]
  simp only [letter, block_position, odd_position]
  rw [Finset.sum_eq_single (block a)]
  · by_cases h : block a = block b
    · simp only [eq, h, eq_self, ite_true, true_and, Fintype.sum_bool]
      cases odd a <;> cases odd b <;> simp [one_add_one_eq_two]
    · simp [eq, h, Ne.symm h]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem independent : LinearIndependent Qbar (letter Qbar) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have zero (x : Fin 6) : (∑ i, c i * letter Qbar i x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc x
  have h : c a * 2 = 0 := calc
    _ = ∑ i, c i * (∑ x, letter Qbar i x * letter Qbar a x) := by
      simp_rw [letter_pair Qbar, mul_ite, mul_zero]
      simp
    _ = ∑ x, (∑ i, c i * letter Qbar i x) * letter Qbar a x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [zero]
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

variable {Γ : Type} [Group Γ]

/-- The trivial characters have degree one, and the other three have the designated degrees. -/
def degree (degrees : Fin 3 → Γ) (a : Fin 6) : Γ :=
  if odd a then degrees (block a) else 1

@[simp] theorem degree_activeLetter (degrees : Fin 3 → Γ) (i : Fin 3) :
    degree degrees (activeLetter i) = degrees i := by
  simp [degree, activeLetter]

/-- The basis with degrees selected by the nontrivial characters. -/
noncomputable def lettering (degrees : Fin 3 → Γ) : Lettering 6 Γ :=
  ⟨letter Qbar, by exact independent, degree degrees⟩

theorem dualLetter_value (degrees : Fin 3 → Γ) (a x : Fin 6) :
    (lettering degrees).dualLetter a x = letter Qbar a x / 2 := by
  have h : (lettering degrees).dualLetter a = (fun y => letter Qbar a y / 2) := by
    apply Lettering.dualLetter_eq
    intro b
    change (∑ y, letter Qbar a y / 2 * letter Qbar b y) = _
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, letter_pair]
    by_cases h : a = b <;> simp [h, eq_comm (a := b) (b := a)]
  exact congrFun h x

theorem binaryEquality_active_value (degrees : Fin 3 → Γ) (i : Fin 3) :
    (equality Qbar 6 2).onLetters ![(lettering degrees).letter (activeLetter i),
      (lettering degrees).letter (activeLetter i)] = 2 := by
  rw [Lettering.equality_onLetters (by decide : 0 < 2)]
  change (∑ x : Fin 6, ∏ j : Fin 2, (![letter Qbar (activeLetter i), letter Qbar (activeLetter i)] :
    Fin 2 → Fin 6 → Qbar) j x) = _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [letter_pair, ite_eq_left rfl]

/-- A product of characters is one, zero, or a single character. -/
abbrev Factor := Option (Option (Fin 6))

/-- Multiply another letter into a partial pointwise product. -/
def update : Factor → Fin 6 → Factor
  | none, a => some (some a)
  | some none, _ => some none
  | some (some a), b => some (if block a = block b then some (position (block a, odd a ^^ odd b)) else none)

def factorValue (K : Type) [Ring K] : Factor → Fin 6 → K
  | none, _ => 1
  | some none, _ => 0
  | some (some a), x => letter K a x

theorem factorValue_update (K : Type) [Ring K] (st : Factor) (a x : Fin 6) :
    factorValue K (update st a) x = factorValue K st x * letter K a x := by
  rcases st with _ | (_ | b)
  · simp [update, factorValue]
  · simp [update, factorValue]
  · by_cases h : block b = block a
    · simp only [update, h, factorValue, letter]
      by_cases hx : block a = block x
      · simp only [hx, ite_true]
        cases odd a <;> cases odd b <;> cases odd x <;> simp
      · simp [hx]
    · simp only [update, h, factorValue, letter]
      by_cases hx : block a = block x
      · have hy : block b ≠ block x := fun eq => h (eq.trans hx.symm)
        simp [hy]
      · simp [hx]

theorem factorValue_fold (K : Type) [Ring K] (st : Factor) (word : List (Fin 6)) (x : Fin 6) :
    factorValue K (word.foldl update st) x = factorValue K st x * (word.map fun a => letter K a x).prod := by
  induction word generalizing st with
  | nil => simp
  | cons a word ih =>
    simp only [List.foldl_cons, ih, factorValue_update, List.map_cons, List.prod_cons, mul_assoc]

/-- Sum a factor over the common value at an equality vertex. -/
def factorWeight : Factor → ℕ
  | none => 6
  | some none => 0
  | some (some a) => if odd a then 0 else 2

theorem factorWeight_value (st : Factor) : (factorWeight st : Qbar) = ∑ x, factorValue Qbar st x := by
  rcases st with _ | (_ | a)
  · simp [factorWeight, factorValue]
  · simp [factorWeight, factorValue]
  · simp only [factorWeight, factorValue, letter_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat]

theorem equality_value (degrees : Fin 3 → Γ) {k : ℕ} (positive : 0 < k) (a : Fin k → Fin 6) :
    (equality Qbar 6 k).onLetters (fun i => (lettering degrees).letter (a i)) =
      factorWeight ((List.ofFn a).foldl update none) := by
  calc
    _ = ∑ x : Fin 6, ∏ i : Fin k, letter Qbar (a i) x :=
      Lettering.equality_onLetters positive (fun i => letter Qbar (a i))
    _ = _ := by
      rw [factorWeight_value]
      apply Finset.sum_congr rfl
      intro x _
      rw [factorValue_fold]
      simp only [factorValue, one_mul, List.map_ofFn, Fin.prod_ofFn, Function.comp_apply]

private def factorDegree (degrees : Fin 3 → Γ) : Factor → Γ
  | some (some a) => degree degrees a
  | _ => 1

private theorem factorDegree_update (degrees : Fin 3 → Γ) (square : ∀ i, degrees i * degrees i = 1)
    (st : Factor) (a : Fin 6) (nonzero : update st a ≠ some none) :
    factorDegree degrees (update st a) = factorDegree degrees st * degree degrees a := by
  rcases st with _ | (_ | b)
  · simp [update, factorDegree]
  · exact (nonzero rfl).elim
  · have h : block b = block a := by
      by_contra no
      exact nonzero (by simp [update, no])
    simp only [update, h, factorDegree, degree]
    cases odd b <;> cases odd a <;> simp [square]

private theorem fold_zero (word : List (Fin 6)) : word.foldl update (some none) = some none := by
  induction word <;> simp_all [update]

private theorem factorDegree_fold (degrees : Fin 3 → Γ) (square : ∀ i, degrees i * degrees i = 1)
    (st : Factor) (word : List (Fin 6)) (nonzero : word.foldl update st ≠ some none) :
    factorDegree degrees (word.foldl update st) = factorDegree degrees st * (word.map (degree degrees)).prod := by
  induction word generalizing st with
  | nil => simp
  | cons a word ih =>
    change word.foldl update (update st a) ≠ some none at nonzero
    have good : update st a ≠ some none := fun h => nonzero (h ▸ fold_zero word)
    simp only [List.foldl_cons, ih _ nonzero, factorDegree_update degrees square st a good,
      List.map_cons, List.prod_cons, mul_assoc]

private theorem factorWeight_degree (degrees : Fin 3 → Γ) (st : Factor) (nonzero : factorWeight st ≠ 0) :
    factorDegree degrees st = 1 := by
  rcases st with _ | (_ | a)
  · rfl
  · exact (nonzero rfl).elim
  · by_cases h : odd a
    · exact (nonzero (ite_eq_left h)).elim
    · simp [factorDegree, degree, h]

theorem equality_readsTrivially (degrees : Fin 3 → Γ) (square : ∀ i, degrees i * degrees i = 1)
    {k : ℕ} (positive : 0 < k) : (lettering degrees).ReadsTrivially (equality Qbar 6 k) := by
  intro a support
  change Fin k → Fin 6 at a
  have nonzero : factorWeight ((List.ofFn a).foldl update none) ≠ 0 := by
    intro h
    apply support
    rw [equality_value degrees positive a, h, Nat.cast_zero]
  have good : (List.ofFn a).foldl update none ≠ some none := fun h => nonzero (h ▸ rfl)
  have read := (factorDegree_fold degrees square none (List.ofFn a) good).symm.trans
    (factorWeight_degree degrees _ nonzero)
  have selfInverse (i : Fin 6) : (degree degrees i)⁻¹ = degree degrees i := by
    unfold degree
    split_ifs with h
    · exact inv_eq_of_mul_eq_one_right (square _)
    · exact inv_one
  change (List.ofFn fun i => (degree degrees (a i))⁻¹).prod = 1
  simp only [selfInverse]
  simpa only [factorDegree, one_mul, List.map_ofFn, Function.comp_def] using read

/-- The equality loop has trivial reading in the three-block lettering. -/
theorem loop_readsTrivially (degrees : Fin 3 → Γ) (square : ∀ i, degrees i * degrees i = 1) :
    (lettering degrees).ConstraintReadsTrivially
      (Medial.loopTensor (fun x y : Fin 6 => if x = y then 1 else 0)) := by
  apply Medial.loopTensor_readsTrivially
  intro a b nonzero
  have eval : Medial.inverseWireCoefficient (lettering degrees) (fun x y => if x = y then 1 else 0) a b =
      (if a = b then (2 : Qbar) else 0) / 4 := by
    classical
    simp only [Medial.inverseWireCoefficient, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    simp
    simp_rw [dualLetter_value, div_mul_div_comm, show (2 : Qbar) * 2 = 4 by norm_num]
    rw [← Finset.sum_div, letter_pair]
  have same : a = b := by
    by_contra h
    exact nonzero (by rw [eval, ite_eq_right h, zero_div])
  subst b
  change degree degrees a * degree degrees a = 1
  simp only [degree]
  split_ifs <;> simp [square]

end Undec.SixValues
