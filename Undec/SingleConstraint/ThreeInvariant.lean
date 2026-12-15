module

public import Undec.Statement.Defs

/-! A degree-at-most-three invariant witness for a nonzero tensor on three values. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

private abbrev S3 := Equiv.Perm (Fin 3)

private def rotate : S3 := finRotate 3

private def reflect : S3 := Equiv.swap 1 2

private theorem rotate_cube : rotate * (rotate * rotate) = 1 := by decide

private theorem reflect_square : reflect * reflect = 1 := by decide

private theorem rotate_reflect : rotate * reflect = (reflect * rotate) * rotate := by decide

private theorem enumerate_S3 : ∀ p : S3,
    p = 1 ∨ p = rotate ∨ p = rotate * rotate ∨ p = reflect ∨
      p = reflect * rotate ∨ p = (reflect * rotate) * rotate := by
  decide

private theorem constantOfShifts (f : S3 → Qbar)
    (rotation : ∀ p, f (p * rotate) = f p)
    (reflection : ∀ p, f (p * reflect) = f p) (p : S3) : f p = f 1 := by
  have r : f rotate = f 1 := by simpa only [one_mul] using rotation 1
  have s : f reflect = f 1 := by simpa only [one_mul] using reflection 1
  rcases enumerate_S3 p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rotation, r, s]

private theorem value_at_one_eq_zero (f : S3 → Qbar)
    (rotation : ∀ p, f (p * rotate) = f p) (reflection : ∀ p, f (p * reflect) = f p)
    (total : ∑ p, f p = 0) : f 1 = 0 := by
  simp only [constantOfShifts f rotation reflection, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private noncomputable def triad (values : S3 → Qbar) (η : Qbar) (p : S3) : Qbar :=
  values p + η * values (p * rotate) + η ^ 2 * values ((p * rotate) * rotate)

private theorem fourthOfCube {η : Qbar} (hη : η ^ 3 = 1) : η ^ 2 * η ^ 2 = η := by
  calc
    _ = η ^ 3 * η := by ring
    _ = _ := by rw [hη, one_mul]

private theorem triad_rotate (values : S3 → Qbar) {η : Qbar} (hη : η ^ 3 = 1) (p : S3) :
    triad values η (p * rotate) = η ^ 2 * triad values η p := by
  have cover : ((p * rotate) * rotate) * rotate = p := by
    simp only [mul_assoc, rotate_cube, mul_one]
  have cube : η ^ 2 * η = 1 := by simpa only [pow_succ] using hη
  unfold triad
  rw [cover, mul_add, mul_add, ← mul_assoc, ← mul_assoc (η ^ 2), cube, fourthOfCube hη, one_mul]
  ring

private theorem triad_shiftReflect (values : S3 → Qbar) {η : Qbar} (hη : η ^ 3 = 1) (p : S3) :
    triad values η ((p * rotate) * reflect) = η * triad values η (p * reflect) := by
  have flip : (p * rotate) * reflect = ((p * reflect) * rotate) * rotate := by
    calc
      _ = p * (rotate * reflect) := mul_assoc _ _ _
      _ = p * ((reflect * rotate) * rotate) := congrArg (p * ·) rotate_reflect
      _ = _ := by simp only [mul_assoc]
  rw [flip, triad_rotate values hη, triad_rotate values hη, ← mul_assoc, fourthOfCube hη]

private theorem weightedOrbitSum_eq_zero (values : S3 → Qbar) {k : ℕ}
    (vanish : ∀ t : Fin k → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0)
    (weights : Fin k → Fin 3 → Qbar) (offsets : Fin k → Fin 3 → S3) :
    (∑ p : S3, ∏ i, ∑ j, weights i j * values (p * offsets i j)) = 0 := by
  calc
    _ = ∑ p : S3, ∑ select : Fin k → Fin 3,
        (∏ i, weights i (select i)) * (∏ i, values (p * offsets i (select i))) := by
      simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
    _ = ∑ select : Fin k → Fin 3, (∏ i, weights i (select i)) *
        (∑ p : S3, ∏ i, values (p * offsets i (select i))) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by simp [vanish]

private theorem triadProductSum_eq_zero (values : S3 → Qbar) {k : ℕ}
    (vanish : ∀ t : Fin k → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0)
    (η : Qbar) (offset : Fin k → S3) : (∑ p : S3, ∏ i, triad values η (p * offset i)) = 0 := by
  have term (p : S3) (i : Fin k) :
      (∑ j : Fin 3, η ^ j.val * values (p * (offset i * rotate ^ j.val))) =
        triad values η (p * offset i) := by
    simp [Fin.sum_univ_three, triad, pow_two, mul_assoc]
  simpa only [term] using weightedOrbitSum_eq_zero values vanish (fun _ j => η ^ j.val)
    (fun i j => offset i * rotate ^ j.val)

private theorem triad_eq_zero (values : S3 → Qbar)
    (quadratic : ∀ t : Fin 2 → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0)
    (cubic : ∀ t : Fin 3 → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0)
    {η : Qbar} (hη : η ^ 3 = 1) : triad values η 1 = 0 := by
  let a (p : S3) := triad values η p
  let b (p : S3) := triad values η (p * reflect)
  have a_rotate (p : S3) : a (p * rotate) = η ^ 2 * a p := triad_rotate values hη p
  have b_rotate (p : S3) : b (p * rotate) = η * b p := triad_shiftReflect values hη p
  have a_reflect (p : S3) : a (p * reflect) = b p := rfl
  have b_reflect (p : S3) : b (p * reflect) = a p := by
    simp only [b, a, mul_assoc, reflect_square, mul_one]
  have productSum : (∑ p : S3, a p * b p) = 0 := by
    simpa [Fin.prod_univ_two, a, b] using triadProductSum_eq_zero values quadratic η ![1, reflect]
  have productAtOne : a 1 * b 1 = 0 := by
    apply value_at_one_eq_zero (fun p => a p * b p) _ _ productSum
    · intro p
      rw [a_rotate, b_rotate]
      calc
        _ = η ^ 3 * (a p * b p) := by ring
        _ = _ := by rw [hη, one_mul]
    · intro p
      rw [a_reflect, b_reflect, mul_comm]
  have sumA : (∑ p : S3, a p ^ 3) = 0 := by
    simpa [a, Fin.prod_const] using triadProductSum_eq_zero values cubic η (fun _ => 1)
  have sumB : (∑ p : S3, b p ^ 3) = 0 := by
    simpa [b, Fin.prod_const] using triadProductSum_eq_zero values cubic η (fun _ => reflect)
  have cubesAtOne : a 1 ^ 3 + b 1 ^ 3 = 0 := by
    refine value_at_one_eq_zero (fun p => a p ^ 3 + b p ^ 3) ?_ ?_ ?_
    · intro p
      have sixth : (η ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hη, one_pow]
      rw [a_rotate, b_rotate, mul_pow, mul_pow, sixth, hη, one_mul, one_mul]
    · intro p
      rw [a_reflect, b_reflect, add_comm]
    · rw [Finset.sum_add_distrib, sumA, sumB, add_zero]
  by_contra nonzero
  have bzero := (mul_eq_zero.mp productAtOne).resolve_left nonzero
  exact (pow_ne_zero 3 nonzero) (by simpa [bzero] using cubesAtOne)

private theorem value_eq_zero_of_orbitProducts (values : S3 → Qbar)
    (quadratic : ∀ t : Fin 2 → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0)
    (cubic : ∀ t : Fin 3 → S3, (∑ p : S3, ∏ i, values (p * t i)) = 0) : values 1 = 0 := by
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  have sumRoots : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hω.geom_sum_eq_zero (by decide : 1 < 3)
  have cubeSq : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have zeroOne := triad_eq_zero values quadratic cubic (one_pow 3)
  have zeroRoot := triad_eq_zero values quadratic cubic hω.pow_eq_one
  have zeroRootSq := triad_eq_zero values quadratic cubic cubeSq
  have fourth : (ω ^ 2) ^ 2 = ω := by rw [pow_two, fourthOfCube hω.pow_eq_one]
  have reconstruct : triad values 1 1 + triad values ω 1 + triad values (ω ^ 2) 1 = 3 * values 1 := by
    unfold triad
    rw [fourth]
    simp only [one_pow, one_mul]
    linear_combination sumRoots * (values rotate + values (rotate * rotate))
  rw [zeroOne, zeroRoot, zeroRootSq, add_zero, add_zero] at reconstruct
  exact (mul_eq_zero.mp reconstruct.symm).resolve_left (by norm_num)

/-- The sum of a monomial over the simultaneous action of the six colour permutations. -/
noncomputable def threeColourOrbitMonomial {n k : ℕ} (F : (Fin n → Fin 3) → Qbar)
    (entries : Fin k → Fin n → Fin 3) : Qbar :=
  ∑ permutation : Equiv.Perm (Fin 3), ∏ i, F (permutation ∘ entries i)

/-- A nonzero three-colour tensor has a nonzero orbit sum of degree two or three. -/
theorem exists_nonzero_threeColourOrbitMonomial {n : ℕ} (F : (Fin n → Fin 3) → Qbar)
    (nonzero : F ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ ∃ entries : Fin k → Fin n → Fin 3,
      threeColourOrbitMonomial F entries ≠ 0 := by
  by_contra! vanishes
  apply nonzero
  funext x
  let values (p : S3) := F (p ∘ x)
  have vanishesAt (k : ℕ) (hpos : 1 ≤ k) (hk : k ≤ 3) (t : Fin k → S3) :
      (∑ p : S3, ∏ i, values (p * t i)) = 0 := by
    simpa [threeColourOrbitMonomial, values, Function.comp_def, Equiv.Perm.mul_apply] using
      vanishes k hpos hk (fun i => t i ∘ x)
  change values 1 = 0
  exact value_eq_zero_of_orbitProducts values (vanishesAt 2 (by decide) (by decide))
    (vanishesAt 3 (by decide) (by decide))

end Undec.SingleConstraint
