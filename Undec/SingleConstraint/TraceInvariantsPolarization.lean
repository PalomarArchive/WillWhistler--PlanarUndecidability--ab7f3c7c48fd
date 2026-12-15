module

public import TauCeti.LinearAlgebra.Multilinear.Polarization
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Restitution and polarized homogeneous polynomial invariants. -/

public section

open scoped Nat
open Finset

namespace Undec.TraceInvariants

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommMonoid V] [Module K V] {k : ℕ}

/-- The normalized symmetrization of a multilinear form. -/
noncomputable def symmetricAverage (form : MultilinearMap K (fun _ : Fin k => V) K) :
    MultilinearMap K (fun _ : Fin k => V) K :=
  (k ! : K)⁻¹ • ∑ σ : Equiv.Perm (Fin k), form.domDomCongr σ

omit [CharZero K] in
/-- The multilinear average is recoverable from diagonal evaluations. -/
theorem symmetricAverage_apply (form : MultilinearMap K (fun _ : Fin k => V) K) (x : Fin k → V) :
    symmetricAverage form x = (k ! : K)⁻¹ •
      ∑ S : Finset (Fin k), (-1 : K) ^ S.card • form (fun _ => ∑ i ∈ Sᶜ, x i) := by
  simp only [symmetricAverage, smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply]
  exact congrArg ((k ! : K)⁻¹ • ·)
    (MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl form x).symm

/-- Restitution recovers the original homogeneous evaluation. -/
theorem symmetricAverage_diagonal (form : MultilinearMap K (fun _ : Fin k => V) K) (x : V) :
    symmetricAverage form (fun _ => x) = form (fun _ => x) := by
  simp only [symmetricAverage, smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

omit [CharZero K] in
/-- Invariance on the diagonal implies invariance of the normalized polarization. -/
theorem symmetricAverage_invariant (form : MultilinearMap K (fun _ : Fin k => V) K)
    (g : V →ₗ[K] V) (invariant : ∀ x, form (fun _ => g x) = form (fun _ => x)) (a : Fin k → V) :
    symmetricAverage form (g ∘ a) = symmetricAverage form a := by
  rw [symmetricAverage_apply, symmetricAverage_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, ← map_sum, invariant]

private noncomputable def monomialForm (b : Module.Basis ι K V) (s : ι →₀ ℕ)
    (h : s.toMultiset.card = k) : MultilinearMap K (fun _ : Fin k => V) K :=
  let indices := s.toMultiset.toList
  let hlen : k = indices.length := (Multiset.length_toList _).trans h |>.symm
  (MultilinearMap.mkPiAlgebra K (Fin k) K).compLinearMap
    (fun i => b.coord (indices.get (i.cast hlen)))

omit [CharZero K] in
private theorem monomialForm_diagonal (b : Module.Basis ι K V) (s : ι →₀ ℕ)
    (h : s.toMultiset.card = k) (x : V) :
    monomialForm b s h (fun _ => x) = s.prod fun i e => (b.repr x i) ^ e := by
  let indices := s.toMultiset.toList
  let hlen : k = indices.length := (Multiset.length_toList _).trans h |>.symm
  simp only [monomialForm, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Module.Basis.coord_apply]
  calc
    _ = ∏ i : Fin indices.length, b.repr x (indices.get i) :=
      Equiv.prod_comp (finCongr hlen) (fun i => b.repr x (indices.get i))
    _ = (indices.map (b.repr x)).prod := Fin.prod_univ_fun_getElem indices _
    _ = (s.toMultiset.map (b.repr x)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = _ := by
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

omit [CharZero K] in
private theorem degree_of_support (Q : MvPolynomial ι K) (hQ : Q.IsHomogeneous k) (s : Q.support) :
    s.val.toMultiset.card = k := by
  rw [Finsupp.card_toMultiset]
  exact (hQ.degree_eq_sum_deg_support s.property).symm

private noncomputable def rawPolynomialForm (b : Module.Basis ι K V) (Q : MvPolynomial ι K)
    (hQ : Q.IsHomogeneous k) : MultilinearMap K (fun _ : Fin k => V) K :=
  ∑ s : Q.support, Q.coeff s.val • monomialForm b s.val (degree_of_support Q hQ s)

omit [CharZero K] in
private theorem rawPolynomialForm_diagonal (b : Module.Basis ι K V) (Q : MvPolynomial ι K)
    (hQ : Q.IsHomogeneous k) (x : V) :
    rawPolynomialForm b Q hQ (fun _ => x) = MvPolynomial.eval (b.repr x) Q := by
  simp only [rawPolynomialForm, _root_.sum_apply, smul_apply, smul_eq_mul,
    monomialForm_diagonal, ← Finset.attach_eq_univ]
  calc
    _ = ∑ m ∈ Q.support, Q.coeff m * m.prod (fun i e => (b.repr x i) ^ e) :=
      Finset.sum_attach Q.support (fun m => Q.coeff m * m.prod fun i e => (b.repr x i) ^ e)
    _ = MvPolynomial.eval (b.repr x) (∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m)) := by
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
    _ = _ := congrArg (MvPolynomial.eval (b.repr x)) Q.support_sum_monomial_coeff

/-- Polarize an exact homogeneous polynomial in the chosen coordinates. -/
noncomputable def polynomialPolarization (b : Module.Basis ι K V) (Q : MvPolynomial ι K)
    (hQ : Q.IsHomogeneous k) : MultilinearMap K (fun _ : Fin k => V) K :=
  symmetricAverage (rawPolynomialForm b Q hQ)

/-- Evaluating the polarization at equal arguments gives the original polynomial. -/
theorem polynomialPolarization_diagonal (b : Module.Basis ι K V) (Q : MvPolynomial ι K)
    (hQ : Q.IsHomogeneous k) (x : V) :
    polynomialPolarization b Q hQ (fun _ => x) = MvPolynomial.eval (b.repr x) Q := by
  rw [polynomialPolarization, symmetricAverage_diagonal, rawPolynomialForm_diagonal]

omit [CharZero K] in
/-- A linear symmetry of the homogeneous polynomial preserves its polarization. -/
theorem polynomialPolarization_invariant (b : Module.Basis ι K V) (Q : MvPolynomial ι K)
    (hQ : Q.IsHomogeneous k) (g : V →ₗ[K] V)
    (invariant : ∀ x, MvPolynomial.eval (b.repr (g x)) Q = MvPolynomial.eval (b.repr x) Q)
    (a : Fin k → V) : polynomialPolarization b Q hQ (g ∘ a) = polynomialPolarization b Q hQ a := by
  apply symmetricAverage_invariant
  intro x
  simpa only [rawPolynomialForm_diagonal] using invariant x

end Undec.TraceInvariants
