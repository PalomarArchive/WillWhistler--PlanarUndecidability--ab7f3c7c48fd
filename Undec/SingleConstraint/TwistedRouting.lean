module

public import Undec.SingleConstraint.KleinFourier

/-! Signed permutations of the Klein character tensors. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

abbrev FourTuple (n : ℕ) := Fin n → Fin 4

noncomputable def characterProduct {n : ℕ} (letters states : FourTuple n) : Qbar :=
  ∏ i, kleinLettering.letter (letters i) (states i)

noncomputable def dualProduct {n : ℕ} (letters states : FourTuple n) : Qbar :=
  ∏ i, kleinLettering.dualLetter (letters i) (states i)

noncomputable def twistPhase {n : ℕ} (letters : FourTuple n) : Qbar :=
  (tupleSign (List.ofFn (kleinNumber ∘ letters)) : Qbar)

theorem twistPhase_squared {n : ℕ} (a : FourTuple n) : twistPhase a * twistPhase a = 1 := by
  rw [twistPhase, ← Int.cast_mul, tupleSign_squared, Int.cast_one]

theorem sum_dualProduct_characterProduct {n : ℕ} (a b : FourTuple n) :
    (∑ x : FourTuple n, dualProduct a x * characterProduct b x) = if a = b then 1 else 0 := by
  classical
  simp only [dualProduct, characterProduct, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : Fin 4) =>
    kleinLettering.dualLetter (a i) x * kleinLettering.letter (b i) x)]
  have pair (i : Fin n) :
      (∑ x, kleinLettering.dualLetter (a i) x * kleinLettering.letter (b i) x) =
        if a i = b i then 1 else 0 := by
    simpa only [mul_comm, eq_comm] using kleinLettering.sum_letter_mul_dualLetter (b i) (a i)
  simp only [pair, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

theorem sum_characterProduct_dualProduct {n : ℕ} (x y : FourTuple n) :
    (∑ a : FourTuple n, characterProduct a x * dualProduct a y) = if x = y then 1 else 0 := by
  classical
  simp only [dualProduct, characterProduct, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin 4) =>
    kleinLettering.letter a (x i) * kleinLettering.dualLetter a (y i))]
  have pair (i : Fin n) :
      (∑ a, kleinLettering.letter a (x i) * kleinLettering.dualLetter a (y i)) =
        if x i = y i then 1 else 0 := by
    simpa only [mul_comm, eq_comm] using kleinLettering.sum_dualLetter_mul_letter (y i) (x i)
  simp only [pair, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private noncomputable def signedFourier (n : ℕ) : RoutingMatrix 4 n :=
  Matrix.of fun x a => characterProduct a x * twistPhase a

private noncomputable def inverseSignedFourier (n : ℕ) : RoutingMatrix 4 n :=
  Matrix.of fun a x => dualProduct a x * twistPhase a

private theorem signedFourier_mul_inverse (n : ℕ) : signedFourier n * inverseSignedFourier n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ a, characterProduct a x * twistPhase a * (dualProduct a y * twistPhase a)) = _
  have cancel (a : FourTuple n) : characterProduct a x * twistPhase a * (dualProduct a y * twistPhase a) =
      characterProduct a x * dualProduct a y := by
    rw [mul_mul_mul_comm, twistPhase_squared, mul_one]
  rw [Finset.sum_congr rfl fun a _ => cancel a, sum_characterProduct_dualProduct]

private theorem inverseSignedFourier_mul (n : ℕ) : inverseSignedFourier n * signedFourier n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ x, dualProduct a x * twistPhase a * (characterProduct b x * twistPhase b)) = _
  simp_rw [mul_mul_mul_comm (dualProduct a _) (twistPhase a), ← Finset.sum_mul,
    sum_dualProduct_characterProduct]
  by_cases same : a = b
  · simp [same, twistPhase_squared]
  · simp [same]

/-- A permutation conjugated by the signed Fourier change of basis. -/
@[no_expose] noncomputable def twistedRoute {n : ℕ} (p : Equiv.Perm (Fin n)) : RoutingMatrix 4 n :=
  signedFourier n * (route 4 p * inverseSignedFourier n)

@[simp] theorem twistedRoute_one (n : ℕ) : twistedRoute (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [twistedRoute, route_one, one_mul, signedFourier_mul_inverse]

theorem twistedRoute_mul {n : ℕ} (p r : Equiv.Perm (Fin n)) :
    twistedRoute (p * r) = twistedRoute p * twistedRoute r := by
  rw [twistedRoute, route_mul]
  symm
  calc
    _ = signedFourier n * (route 4 p * ((inverseSignedFourier n * signedFourier n) *
        (route 4 r * inverseSignedFourier n))) := by simp [twistedRoute, Matrix.mul_assoc]
    _ = _ := by rw [inverseSignedFourier_mul, one_mul, Matrix.mul_assoc]

/-- The computational form of the signed routing matrix, on physical states. -/
theorem twistedRoute_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (row col : FourTuple n) :
    twistedRoute p row col = ∑ a : FourTuple n,
      (characterProduct a row * twistPhase a) * (dualProduct (a ∘ p) col * twistPhase (a ∘ p)) := by
  unfold twistedRoute
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply]
  simp only [route, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, signedFourier, inverseSignedFourier]

theorem phase_split {m n : ℕ} (a : FourTuple (m + n)) :
    twistPhase a = twistPhase (a ∘ Fin.castAdd n) * twistPhase (a ∘ Fin.natAdd m) *
      (pauliSign (totalKleinDegree (a ∘ Fin.castAdd n)) (totalKleinDegree (a ∘ Fin.natAdd m)) : Qbar) := by
  unfold twistPhase totalKleinDegree
  rw [List.ofFn_add, tupleSign_append, Int.cast_mul, Int.cast_mul]
  rfl

private theorem degree_permutation {n : ℕ} (a : FourTuple n) (p : Equiv.Perm (Fin n)) :
    totalKleinDegree (a ∘ p) = totalKleinDegree a := by
  simp only [totalKleinDegree, Fin.sum_ofFn]
  exact Equiv.sum_comp p (kleinNumber ∘ a)

def splitTuple (m n : ℕ) : FourTuple (m + n) ≃ FourTuple m × FourTuple n where
  toFun a := (a ∘ Fin.castAdd n, a ∘ Fin.natAdd m)
  invFun a := Fin.append a.1 a.2
  left_inv a := by
    funext i
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
  right_inv a := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

private theorem phases_block {m n : ℕ} (a : FourTuple (m + n)) (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) :
    twistPhase a * twistPhase (a ∘ blockPerm p r) =
      (twistPhase (a ∘ Fin.castAdd n) * twistPhase ((a ∘ Fin.castAdd n) ∘ p)) *
        (twistPhase (a ∘ Fin.natAdd m) * twistPhase ((a ∘ Fin.natAdd m) ∘ r)) := by
  have first : (a ∘ blockPerm p r) ∘ Fin.castAdd n = (a ∘ Fin.castAdd n) ∘ p := by
    funext i
    simp only [Function.comp_apply, blockPerm_left]
  have second : (a ∘ blockPerm p r) ∘ Fin.natAdd m = (a ∘ Fin.natAdd m) ∘ r := by
    funext i
    simp only [Function.comp_apply, blockPerm_right]
  rw [phase_split a, phase_split (a ∘ blockPerm p r), first, second, degree_permutation, degree_permutation]
  let ε : ℤ := pauliSign (totalKleinDegree (a ∘ Fin.castAdd n)) (totalKleinDegree (a ∘ Fin.natAdd m))
  calc
    _ = ((twistPhase (a ∘ Fin.castAdd n) * twistPhase ((a ∘ Fin.castAdd n) ∘ p)) *
        (twistPhase (a ∘ Fin.natAdd m) * twistPhase ((a ∘ Fin.natAdd m) ∘ r))) *
        ((ε : Qbar) * ε) := by dsimp only [ε]; ring
    _ = _ := by
      dsimp only [ε]
      rw [← Int.cast_mul, pauliSign_squared, Int.cast_one, mul_one]

/-- Moving letters separately in two disjoint blocks has no extra phase. -/
theorem twistedRoute_block {m n : ℕ} (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) :
    twistedRoute (blockPerm p r) = horizontalMatrix (twistedRoute p) (twistedRoute r) := by
  ext row col
  change twistedRoute (blockPerm p r) row col =
    twistedRoute p (row ∘ Fin.castAdd n) (col ∘ Fin.castAdd n) *
      twistedRoute r (row ∘ Fin.natAdd m) (col ∘ Fin.natAdd m)
  rw [twistedRoute_apply, twistedRoute_apply, twistedRoute_apply, Finset.sum_mul_sum]
  let term (b : FourTuple m × FourTuple n) :=
    ((characterProduct b.1 (row ∘ Fin.castAdd n) * twistPhase b.1) *
      (dualProduct (b.1 ∘ p) (col ∘ Fin.castAdd n) * twistPhase (b.1 ∘ p))) *
    ((characterProduct b.2 (row ∘ Fin.natAdd m) * twistPhase b.2) *
      (dualProduct (b.2 ∘ r) (col ∘ Fin.natAdd m) * twistPhase (b.2 ∘ r)))
  refine Eq.trans ?_ (Fintype.sum_prod_type term)
  refine Fintype.sum_equiv (splitTuple m n) _ _ (fun a => ?_)
  have first : (a ∘ blockPerm p r) ∘ Fin.castAdd n = (a ∘ Fin.castAdd n) ∘ p := by
    funext i
    simp only [Function.comp_apply, blockPerm_left]
  have second : (a ∘ blockPerm p r) ∘ Fin.natAdd m = (a ∘ Fin.natAdd m) ∘ r := by
    funext i
    simp only [Function.comp_apply, blockPerm_right]
  have splitChar : characterProduct a row = characterProduct (a ∘ Fin.castAdd n) (row ∘ Fin.castAdd n) *
      characterProduct (a ∘ Fin.natAdd m) (row ∘ Fin.natAdd m) := by
    exact Fin.prod_univ_add _
  have splitDual : dualProduct (a ∘ blockPerm p r) col =
      dualProduct ((a ∘ Fin.castAdd n) ∘ p) (col ∘ Fin.castAdd n) *
        dualProduct ((a ∘ Fin.natAdd m) ∘ r) (col ∘ Fin.natAdd m) := by
    rw [← first, ← second]
    exact Fin.prod_univ_add _
  change (characterProduct a row * twistPhase a) * (dualProduct (a ∘ blockPerm p r) col * twistPhase (a ∘ blockPerm p r)) = _
  rw [mul_mul_mul_comm, phases_block, splitChar, splitDual]
  dsimp [splitTuple, term]
  ring

private def twoLetters : FourTuple 2 ≃ Fin 4 × Fin 4 where
  toFun a := (a 1, a 0)
  invFun p := ![p.2, p.1]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem phase_two (a : FourTuple 2) : twistPhase a = (pauliSign (kleinNumber (a 0)) (kleinNumber (a 1)) : Qbar) := by
  simp [twistPhase, List.ofFn_succ, tupleSign, Fin.succ_zero_eq_one]

private theorem swap_phase (a : FourTuple 2) :
    twistPhase a * twistPhase (a ∘ Equiv.swap 0 1) =
      (crossingSign (kleinNumber (a 1)) (kleinNumber (a 0)) : Qbar) := by
  simp only [phase_two, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    crossingSign_factor, Int.cast_mul]
  exact mul_comm _ _

theorem twistedRoute_two : twistedRoute (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
    Matrix.of (fun row col => twistedCrossing (operatorAssignment 2 row col)) := by
  ext row col
  rw [twistedRoute_apply, Matrix.of_apply, twistedCrossing_fourier]
  simp_rw [Finset.sum_div]
  let term (b : Fin 4 × Fin 4) :=
    ((crossingSign (kleinNumber b.1) (kleinNumber b.2) : Qbar) *
      character (kleinNumber b.1) (col 0) * character (kleinNumber b.2) (col 1) *
      character (kleinNumber b.1) (row 1) * character (kleinNumber b.2) (row 0)) / 16
  change _ = ∑ g, ∑ h, term (g, h)
  rw [← Fintype.sum_prod_type term]
  refine Fintype.sum_equiv twoLetters _ _ (fun a => ?_)
  rw [mul_mul_mul_comm, swap_phase]
  change ((characterProduct a row * dualProduct (a ∘ Equiv.swap 0 1) col) *
    (crossingSign (kleinNumber (a 1)) (kleinNumber (a 0)) : Qbar)) =
    ((crossingSign (kleinNumber (a 1)) (kleinNumber (a 0)) : Qbar) *
      character (kleinNumber (a 1)) (col 0) * character (kleinNumber (a 0)) (col 1) *
      character (kleinNumber (a 1)) (row 1) * character (kleinNumber (a 0)) (row 0)) / 16
  simp only [characterProduct, dualProduct, Fin.prod_univ_two, kleinLettering_dual, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  change ((character (kleinNumber (a 0)) (row 0) * character (kleinNumber (a 1)) (row 1)) *
    (character (kleinNumber (a 1)) (col 0) / 4 * (character (kleinNumber (a 0)) (col 1) / 4))) * _ = _
  ring

/-- Every signed routing permutation admits a linear combination of plane
equality wirings. -/
theorem twistedRoute_mem_wiringSpan {n : ℕ} (p : Equiv.Perm (Fin n)) : twistedRoute p ∈ wiringSpan 4 n :=
  operator_mem_wiringSpan (fun _ => twistedRoute) twistedRoute_one (fun _ => twistedRoute_mul)
    (fun _ _ => twistedRoute_block) (twistedRoute_two.symm ▸ twistedCrossing_mem_wiringSpan) p

/-- The signed routing sends a pure character tensor to the permuted
character tensor with the two boundary phases. -/
theorem twistedRoute_characterProduct {n : ℕ} (p : Equiv.Perm (Fin n)) (row a : FourTuple n) :
    (∑ col : FourTuple n, twistedRoute p row col * characterProduct a col) =
      (twistPhase (a ∘ p.symm) * twistPhase a) * characterProduct (a ∘ p.symm) row := by
  classical
  have fixed : (a ∘ p.symm) ∘ p = a := by
    funext i
    simp [Function.comp_def]
  have permute (b : FourTuple n) : b ∘ p = a ↔ b = a ∘ p.symm := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (p.symm i)
    · rintro rfl
      exact fixed
  calc
    _ = ∑ b : FourTuple n, (characterProduct b row * twistPhase b * twistPhase (b ∘ p)) *
        ∑ col : FourTuple n, dualProduct (b ∘ p) col * characterProduct a col := by
      simp only [twistedRoute_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [sum_dualProduct_characterProduct, permute, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), fixed]
      ring

end Undec.SingleConstraint
