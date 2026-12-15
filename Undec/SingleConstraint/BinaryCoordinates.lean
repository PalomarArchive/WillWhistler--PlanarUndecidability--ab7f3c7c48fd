module

public import Undec.SingleConstraint.BinaryForms
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-! Affine coordinates and the coefficient space for binary forms. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable (K : Type*) [CommRing K]

/-- The affine equation of a form, obtained by substituting one for its
second variable. -/
noncomputable def binaryAffine : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom.comp (TauCeti.dehomogenize (1 : Fin 2))

variable {K}

@[simp] theorem binaryAffine_X_zero :
    binaryAffine K (X (0 : Fin 2)) = Polynomial.X := by
  have h : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
  rw [binaryAffine, AlgHom.comp_apply, ← h, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
  simp [MvPolynomial.uniqueAlgEquiv]

@[simp] theorem binaryAffine_X_one :
    binaryAffine K (X (1 : Fin 2)) = 1 := by
  simp [binaryAffine]

/-- The affine equation on a homogeneous subspace determines the form. -/
theorem binaryAffine_injective (n : ℕ) : Function.Injective (fun p : BinaryForm K n => binaryAffine K p.val) := by
  intro p q agree
  apply Subtype.ext
  exact TauCeti.dehomogenize_injOn (R := K) (1 : Fin 2) n p.property q.property
    ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective agree)

@[simp] theorem binaryAffine_monomial (e : Fin 2 →₀ ℕ) (c : K) :
    binaryAffine K (monomial e c) = Polynomial.monomial (e 0) c := by
  rw [binaryAffine, AlgHom.comp_apply, TauCeti.dehomogenize_monomial]
  change (MvPolynomial.uniqueAlgEquiv K (Fin 1)) _ = _
  simp [Fin.succAbove, Polynomial.C_mul_X_pow_eq_monomial]

theorem binaryAffine_degree_le {p : MvPolynomial (Fin 2) K} {n : ℕ}
    (homogeneous : p.IsHomogeneous n) : (binaryAffine K p).natDegree ≤ n := by
  rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  have degree := homogeneous.degree_eq_sum_deg_support he
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at degree
  rw [binaryAffine_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- The exponent vector for the binary monomial with affine degree `i`. -/
noncomputable def formExponent {n : ℕ} (i : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.val, n - i.val]

theorem formExponent_degree {n : ℕ} (i : Fin (n + 1)) :
    (formExponent i).degree = n := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp [formExponent]
  omega

/-- Compose a homogeneous form from the coefficients of its affine equation. -/
noncomputable def fromBinaryCoefficients {n : ℕ} (values : Fin (n + 1) → K) : BinaryForm K n :=
  ⟨∑ i, monomial (formExponent i) (values i),
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial _ (formExponent_degree i))⟩

/-- The affine coefficients identify the binary forms of degree n with a
vector space of dimension n + 1. -/
noncomputable def binaryCoefficients (n : ℕ) : BinaryForm K n ≃ₗ[K] (Fin (n + 1) → K) := by
  let coefficients : BinaryForm K n →ₗ[K] (Fin (n + 1) → K) := {
    toFun := fun p i => (binaryAffine K p.val).coeff i.val
    map_add' := fun p q => by funext i; simp
    map_smul' := fun t p => by funext i; simp }
  apply LinearEquiv.ofBijective coefficients
  constructor
  · intro p q same
    apply binaryAffine_injective n
    apply Polynomial.ext
    intro i
    by_cases hi : i < n + 1
    · exact congrFun same ⟨i, hi⟩
    · have hp : (binaryAffine K p.val).natDegree < i :=
        lt_of_le_of_lt (binaryAffine_degree_le p.property) (by omega)
      have hq : (binaryAffine K q.val).natDegree < i :=
        lt_of_le_of_lt (binaryAffine_degree_le q.property) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp, Polynomial.coeff_eq_zero_of_natDegree_lt hq]
  · intro values
    refine ⟨fromBinaryCoefficients values, ?_⟩
    funext i
    change (binaryAffine K (∑ j, monomial (formExponent j) (values j))).coeff i.val = values i
    have eq (j : Fin (n + 1)) : j.val = i.val ↔ j = i := ⟨Fin.ext, congrArg Fin.val⟩
    simp [Polynomial.finsetSum_coeff, binaryAffine_monomial, formExponent, Polynomial.coeff_monomial, eq]

/-- Invariance under the determinant-one action on binary forms of the given degree. -/
def IsBinaryInvariant {K : Type} [Field K] {n : ℕ} (q : MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : BinaryForm K n),
    aeval (binaryCoefficients n (binaryRepresentation n g p)) q =
      aeval (binaryCoefficients n p) q

end Undec.SingleConstraint
