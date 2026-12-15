module

public import Undec.Network.Lettering

/-! Real and nonnegative tensor entries restrict the degrees of their letters. -/

@[expose] public section

namespace Undec

open scoped BigOperators

/-- Fixing the other ports of a product at nonzero entries leaves a nonzero
multiple of the chosen factor. -/
theorem exists_nonzero_scalar_factor {q n : ℕ} (f : Fin n → Fin q → Qbar)
    (hf : ∀ j, f j ≠ 0) {c : Qbar} (hc : c ≠ 0) {P : Qbar → Prop}
    (hP : ∀ x : Fin n → Fin q, P (c * ∏ j, f j (x j))) (i : Fin n) :
    ∃ b : Qbar, b ≠ 0 ∧ ∀ x, P (b * f i x) := by
  classical
  choose base hbase using fun j => Function.ne_iff.mp (hf j)
  let rest := ∏ j ∈ Finset.univ.erase i, f j (base j)
  have hrest : rest ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hbase j
  refine ⟨c * rest, mul_ne_zero hc hrest, fun x => ?_⟩
  have slice : (∏ j, f j (Function.update base i x j)) = rest * f i x := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simpa only [slice, mul_assoc] using hP (Function.update base i x)

private theorem re_ne_zero (emb : Qbar →ₐ[ℚ] ℂ) {z : Qbar} (hne : z ≠ 0)
    (hreal : (emb z).im = 0) : (emb z).re ≠ 0 := by
  intro hre
  apply hne
  apply emb.injective
  rw [map_zero]
  exact Complex.ext hre hreal

private theorem re_sum {q : ℕ} (emb : Qbar →ₐ[ℚ] ℂ) (f : Fin q → Qbar) :
    (emb (∑ x, f x)).re = ∑ x, (emb (f x)).re :=
  map_sum (Complex.reAddGroupHom.comp emb.toRingHom.toAddMonoidHom) _ _

private theorem sum_ne_zero_of_nonnegative {q : ℕ} (emb : Qbar →ₐ[ℚ] ℂ)
    (f : Fin q → Qbar) (hne : f ≠ 0)
    (h : ∀ x, (emb (f x)).im = 0 ∧ 0 ≤ (emb (f x)).re) : (∑ x, f x) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have pos : 0 < ∑ x, (emb (f x)).re := Finset.sum_pos' (fun y _ => (h y).2)
    ⟨x, Finset.mem_univ _, lt_of_le_of_ne (h x).2 (re_ne_zero emb hx (h x).1).symm⟩
  intro zero
  rw [← re_sum emb, zero, map_zero, Complex.zero_re] at pos
  exact (lt_irrefl 0) pos

/-- The sum of the squares of a nonzero real-valued function is nonzero. -/
theorem selfPairing_ne_zero_of_real {q : ℕ} (emb : Qbar →ₐ[ℚ] ℂ)
    (f : Fin q → Qbar) (hne : f ≠ 0) (hreal : ∀ x, (emb (f x)).im = 0) :
    (∑ x, f x * f x) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have pos : 0 < ∑ x, (emb (f x)).re ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, sq_pos_of_ne_zero (re_ne_zero emb hx (hreal x))⟩
  have realPart : (emb (∑ x, f x * f x)).re = ∑ x, (emb (f x)).re ^ 2 := by
    rw [re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.mul_re, hreal y, zero_mul, sub_zero, pow_two]
  intro zero
  rw [← realPart, zero, map_zero, Complex.zero_re] at pos
  exact (lt_irrefl 0) pos

namespace Lettering

variable {q n : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ)

/-- A letter with a nonzero coordinate sum has neutral degree under unary equality. -/
theorem degree_eq_one_of_sum_ne_zero (graded : L.ReadsTrivially (equality Qbar q 1))
    (a : Fin q) (hn : (∑ x, L.letter a x) ≠ 0) : L.deg a = 1 := by
  let letters : Fin 1 → Fin q := fun _ => a
  have pairing : (equality Qbar q 1).onLetters (fun j => L.letter (letters j)) =
      ∑ x, L.letter a x := calc
    _ = ∑ x, ∏ j : Fin 1, L.letter (letters j) x := equality_onLetters (by decide : 0 < 1) _
    _ = _ := by simp [letters]
  have reading := graded letters (pairing ▸ hn)
  change (List.ofFn fun j : Fin 1 => (L.deg (letters j))⁻¹).prod = 1 at reading
  simpa [letters, List.ofFn_succ] using reading

/-- Two letters with nonzero bilinear pairing have mutually inverse degrees
under binary equality. -/
theorem degree_inv_of_pairing_ne_zero (graded : L.ReadsTrivially (equality Qbar q 2))
    (a b : Fin q) (hn : (∑ x, L.letter a x * L.letter b x) ≠ 0) :
    L.deg b = (L.deg a)⁻¹ := by
  let letters : Fin 2 → Fin q := ![a, b]
  have pairing : (equality Qbar q 2).onLetters (fun j => L.letter (letters j)) =
      ∑ x, L.letter a x * L.letter b x := calc
    _ = ∑ x, ∏ j : Fin 2, L.letter (letters j) x := equality_onLetters (by decide : 0 < 2) _
    _ = _ := by simp [letters, Fin.prod_univ_two]
  have reading := graded letters (pairing ▸ hn)
  change (List.ofFn fun j : Fin 2 => (L.deg (letters j))⁻¹).prod = 1 at reading
  have h : (L.deg a)⁻¹ * (L.deg b)⁻¹ = 1 := by simpa [letters, List.ofFn_succ] using reading
  exact (mul_inv_eq_one.mp h).symm

/-- A nonzero real unary function has two supported coordinates of inverse
degree whenever binary equality is graded. The two coordinates may coincide. -/
theorem exists_inverse_degree_coefficients (emb : Qbar →ₐ[ℚ] ℂ)
    (graded : L.ReadsTrivially (equality Qbar q 2)) (f : Fin q → Qbar) (hne : f ≠ 0)
    (hreal : ∀ x, (emb (f x)).im = 0) :
    ∃ a b : Fin q, L.basis.repr f a ≠ 0 ∧ L.basis.repr f b ≠ 0 ∧
      L.deg b = (L.deg a)⁻¹ := by
  let coeff := L.basis.repr f
  have expansion (x : Fin q) : f x = ∑ a, coeff a * L.letter a x := by
    simpa only [coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis_apply] using
      (congrFun (L.basis.sum_repr f) x).symm
  let term (a b x : Fin q) := coeff a * coeff b * (L.letter a x * L.letter b x)
  have expandPairing : (∑ x, f x * f x) = ∑ a, ∑ b, ∑ x, term a b x := by
    calc
      _ = ∑ x, ∑ a, ∑ b, term a b x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [expansion x, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp [term]; ring
      _ = ∑ a, ∑ x, ∑ b, term a b x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have expandedNonzero : (∑ a, ∑ b, ∑ x, term a b x) ≠ 0 :=
    expandPairing ▸ selfPairing_ne_zero_of_real emb f hne hreal
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero expandedNonzero
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have product : coeff a * coeff b * (∑ x, L.letter a x * L.letter b x) ≠ 0 := by
    simpa only [term, Finset.mul_sum] using hb
  obtain ⟨hcoeff, hpair⟩ := mul_ne_zero_iff.mp product
  obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hcoeff
  exact ⟨a, b, ha', hb', L.degree_inv_of_pairing_ne_zero graded a b hpair⟩

/-- A nonzero scalar making a unary function real leaves the same supported coordinates. -/
theorem exists_inverse_degree_coefficients_of_real_smul (emb : Qbar →ₐ[ℚ] ℂ)
    (graded : L.ReadsTrivially (equality Qbar q 2)) (f : Fin q → Qbar) (hne : f ≠ 0)
    {b : Qbar} (hb : b ≠ 0) (hreal : ∀ x, (emb (b * f x)).im = 0) :
    ∃ a a' : Fin q, L.basis.repr f a ≠ 0 ∧ L.basis.repr f a' ≠ 0 ∧
      L.deg a' = (L.deg a)⁻¹ := by
  have hreal' (x : Fin q) : (emb ((b • f) x)).im = 0 := hreal x
  obtain ⟨a, a', ha, ha', hdegrees⟩ :=
    L.exists_inverse_degree_coefficients emb graded (b • f) (smul_ne_zero hb hne) hreal'
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at ha ha'
  exact ⟨a, a', ha.2, ha'.2, hdegrees⟩

/-- Lemma 9.18(1). In a nonnegative tile, each letter has degree one if the
lettering grades unary equality. -/
theorem tile_degrees_eq_one_of_nonnegative (emb : Qbar →ₐ[ℚ] ℂ)
    (graded : L.ReadsTrivially (equality Qbar q 1)) (a : Fin n → Fin q)
    (hn : ∀ x, (emb ((L.tile a).table x)).im = 0 ∧ 0 ≤ (emb ((L.tile a).table x)).re) :
    ∀ i, L.deg (a i) = 1 := by
  intro i
  have nonzero (j : Fin n) : L.letter (a j) ≠ 0 := L.independent.ne_zero _
  obtain ⟨b, hb, hslice⟩ := exists_nonzero_scalar_factor (fun j => L.letter (a j)) nonzero
    (c := 1) one_ne_zero (P := fun z => (emb z).im = 0 ∧ 0 ≤ (emb z).re)
    (fun x => by simpa only [one_mul, tile] using hn x) i
  let f := L.letter (a i)
  have hsum := sum_ne_zero_of_nonnegative emb (b • f) (smul_ne_zero hb (nonzero i)) hslice
  apply L.degree_eq_one_of_sum_ne_zero graded
  intro zero
  apply hsum
  change (∑ x, b * f x) = 0
  rw [← Finset.mul_sum, show (∑ x, f x) = 0 from zero, mul_zero]

/-- Lemma 9.18(2). In a real tile, each letter has degree of order at most
two if the lettering grades binary equality. -/
theorem tile_degrees_square_of_real (emb : Qbar →ₐ[ℚ] ℂ)
    (graded : L.ReadsTrivially (equality Qbar q 2)) (a : Fin n → Fin q)
    (hreal : ∀ x, (emb ((L.tile a).table x)).im = 0) : ∀ i, L.deg (a i) ^ 2 = 1 := by
  intro i
  have nonzero (j : Fin n) : L.letter (a j) ≠ 0 := L.independent.ne_zero _
  obtain ⟨b, hb, hslice⟩ := exists_nonzero_scalar_factor (fun j => L.letter (a j)) nonzero
    (c := 1) one_ne_zero (P := fun z => (emb z).im = 0)
    (fun x => by simpa only [one_mul, tile] using hreal x) i
  obtain ⟨j, k, hj, hk, degrees⟩ := L.exists_inverse_degree_coefficients_of_real_smul emb graded
    (L.letter (a i)) (nonzero i) hb hslice
  have supported {z : Fin q} (hz : L.basis.repr (L.letter (a i)) z ≠ 0) : a i = z := by
    by_contra h
    exact hz (by rw [← L.basis_apply, Module.Basis.repr_self_apply, ite_eq_right h])
  rw [← supported hj, ← supported hk] at degrees
  calc
    _ = L.deg (a i) * L.deg (a i) := pow_two _
    _ = (L.deg (a i))⁻¹ * L.deg (a i) := congrArg (· * L.deg (a i)) degrees
    _ = 1 := inv_mul_cancel _

end Lettering

end Undec
