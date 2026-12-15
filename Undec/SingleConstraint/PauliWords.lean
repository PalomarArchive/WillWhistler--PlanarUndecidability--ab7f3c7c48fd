module

public import Undec.SingleConstraint.TwistedCrossing

/-! The cocycle and Pauli products in the four-value dictionary. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

theorem binarySign_add : ∀ a b, binarySign (a + b) = binarySign a * binarySign b := by decide

theorem binarySign_squared : ∀ a, binarySign a * binarySign a = 1 := by decide

theorem klein_add_self : ∀ g : Klein, g + g = 0 := by decide

theorem crossingSign_swap : ∀ g h, crossingSign g h = crossingSign h g := by decide

theorem crossingSign_factor : ∀ g h, crossingSign g h = pauliSign g h * pauliSign h g := by decide

theorem crossingSign_add_right (g h p : Klein) :
    crossingSign g (h + p) = crossingSign g h * crossingSign g p := by
  simp [crossingSign, mul_add, binarySign_add]
  ac_rfl

theorem pauliSign_add_left (g h p : Klein) : pauliSign (g + h) p = pauliSign g p * pauliSign h p := by
  simp [pauliSign, add_mul, binarySign_add]

theorem pauliSign_add_right (g h p : Klein) : pauliSign g (h + p) = pauliSign g h * pauliSign g p := by
  simp [pauliSign, mul_add, binarySign_add]

@[simp] theorem pauliSign_zero_left (g : Klein) : pauliSign 0 g = 1 := by simp [pauliSign, binarySign]

@[simp] theorem pauliSign_zero_right (g : Klein) : pauliSign g 0 = 1 := by simp [pauliSign, binarySign]

theorem pauliSign_squared (g h : Klein) : pauliSign g h * pauliSign g h = 1 := binarySign_squared _

/-- The product of the cocycle over all pairs of positions in order. -/
def tupleSign : List Klein → ℤ
  | [] => 1
  | g :: rest => pauliSign g rest.sum * tupleSign rest

theorem tupleSign_append (xs ys : List Klein) :
    tupleSign (xs ++ ys) = tupleSign xs * tupleSign ys * pauliSign xs.sum ys.sum := by
  induction xs with
  | nil => simp [tupleSign]
  | cons g xs ih =>
    simp only [List.cons_append, tupleSign, List.sum_append, List.sum_cons, ih,
      pauliSign_add_left, pauliSign_add_right]
    ring

theorem tupleSign_squared (xs : List Klein) : tupleSign xs * tupleSign xs = 1 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    change (pauliSign g xs.sum * tupleSign xs) * (pauliSign g xs.sum * tupleSign xs) = 1
    rw [mul_mul_mul_comm, pauliSign_squared, ih, one_mul]

theorem tupleSign_rotate (g : Klein) (xs : List Klein) (zero : (g :: xs).sum = 0) :
    tupleSign (xs ++ [g]) = tupleSign (g :: xs) := by
  have sum : xs.sum = g := by
    calc
      _ = (g + g) + xs.sum := by rw [klein_add_self, zero_add]
      _ = g := by rw [add_assoc, show g + xs.sum = 0 from zero, add_zero]
  rw [tupleSign_append]
  simp [tupleSign, sum, mul_comm]

/-- The sign acquired by reversing a balanced word is the product of its
self-pairing signs. -/
theorem tupleSign_reverse (xs : List Klein) :
    tupleSign xs.reverse = tupleSign xs *
      (xs.map fun g => pauliSign g g).prod * pauliSign xs.sum xs.sum := by
  induction xs with
  | nil => simp [tupleSign]
  | cons g xs ih =>
    rw [List.reverse_cons, tupleSign_append, ih]
    simp only [tupleSign, List.sum_cons, List.sum_nil, add_zero, pauliSign_zero_right,
      mul_one, List.map_cons, List.prod_cons, List.sum_reverse, pauliSign_add_left, pauliSign_add_right]
    have regroup : (tupleSign xs * (List.map (fun g => pauliSign g g) xs).prod * pauliSign xs.sum xs.sum) *
          pauliSign xs.sum g =
        (tupleSign xs * (List.map (fun g => pauliSign g g) xs).prod * pauliSign xs.sum xs.sum) *
          pauliSign xs.sum g * ((pauliSign g xs.sum * pauliSign g xs.sum) *
            (pauliSign g g * pauliSign g g)) := by
      rw [pauliSign_squared, pauliSign_squared, mul_one, mul_one]
    rw [regroup]
    ring

theorem tupleSign_reverse_of_zero (xs : List Klein) (zero : xs.sum = 0) :
    tupleSign xs.reverse = tupleSign xs * (xs.map fun g => pauliSign g g).prod := by
  rw [tupleSign_reverse, zero, pauliSign_zero_left, mul_one]

/-- The signed permutation matrix `X^g₁ Z^g₂` over the integers. -/
def pauliInteger (g : Klein) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if (i.val : ZMod 2) = (j.val : ZMod 2) + g.1 then binarySign (g.2 * (j.val : ZMod 2)) else 0

set_option maxRecDepth 3000 in
private theorem pauliInteger_mul : ∀ g h : Klein, ∀ i j,
    (pauliInteger g * pauliInteger h) i j = pauliSign g h * pauliInteger (g + h) i j := by
  decide

private theorem pauliInteger_trace : ∀ g : Klein,
    Matrix.trace (pauliInteger g) = if g = 0 then 2 else 0 := by decide

private theorem pauliInteger_zero : ∀ i j : Fin 2, pauliInteger 0 i j = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The Pauli basis elements over the algebraic numbers. -/
noncomputable def pauli (g : Klein) : Matrix (Fin 2) (Fin 2) Qbar :=
  (pauliInteger g).map (Int.castRingHom Qbar)

theorem pauli_mul (g h : Klein) :
    pauli g * pauli h = (pauliSign g h : Qbar) • pauli (g + h) := by
  ext i j
  have eq := congrArg (Int.castRingHom Qbar) (pauliInteger_mul g h i j)
  simp only [Matrix.mul_apply, map_sum, map_mul] at eq
  have coe (n : ℤ) : (Int.castRingHom Qbar) n = (n : Qbar) := rfl
  simpa only [pauli, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe] using eq

@[simp] theorem pauli_trace (g : Klein) : Matrix.trace (pauli g) = if g = 0 then 2 else 0 := by
  have eq := congrArg (Int.castRingHom Qbar) (pauliInteger_trace g)
  simp only [Matrix.trace, Matrix.diag, map_sum, apply_ite (Int.castRingHom Qbar), map_ofNat, map_zero] at eq
  simpa only [pauli, Matrix.trace, Matrix.diag, Matrix.map_apply] using eq

@[simp] theorem pauli_zero : pauli 0 = 1 := by
  ext i j
  simp only [pauli, Matrix.map_apply, pauliInteger_zero, Matrix.one_apply, apply_ite (Int.castRingHom Qbar),
    map_one, map_zero]

/-- Each Pauli matrix is a unit with inverse given by its self-pairing sign. -/
noncomputable def pauliUnit (g : Klein) : (Matrix (Fin 2) (Fin 2) Qbar)ˣ where
  val := pauli g
  inv := (pauliSign g g : Qbar) • pauli g
  val_inv := by
    rw [Matrix.mul_smul, pauli_mul, klein_add_self, pauli_zero, smul_smul,
      ← Int.cast_mul, pauliSign_squared, Int.cast_one, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, pauli_mul, klein_add_self, pauli_zero, smul_smul,
      ← Int.cast_mul, pauliSign_squared, Int.cast_one, one_smul]

theorem pauli_word : ∀ xs : List Klein, (xs.map pauli).prod = (tupleSign xs : Qbar) • pauli xs.sum
  | [] => by simp [tupleSign]
  | g :: xs => by
    simp only [List.map_cons, List.prod_cons, pauli_word xs, Matrix.mul_smul, pauli_mul,
      smul_smul, List.sum_cons, tupleSign, Int.cast_mul, mul_comm]

end Undec.SingleConstraint
