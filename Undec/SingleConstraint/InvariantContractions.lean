module

public import Undec.SingleConstraint.PartitionClosures
public import Undec.SingleConstraint.TraceInvariantsPolarization
public import Mathlib.LinearAlgebra.Pi

/-! Homogeneous colour invariants are uniform sums of equality contractions. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

/-- The entry table of an arity-`n` tensor on `q` colours. -/
abbrev TensorEntries (q n : ℕ) := (Fin n → Fin q) → Qbar

/-- The ports of `k` ordered copies of a tensor of arity `n`. -/
abbrev CopyPorts (k n : ℕ) := Σ _ : Fin k, Fin n

noncomputable def copyWeight {q n k : ℕ} (F : TensorEntries q n) (a : CopyPorts k n → Fin q) : Qbar :=
  ∏ i : Fin k, F (fun j => a ⟨i, j⟩)

/-- Equality closures as functions of a single tensor repeated `k` times. -/
noncomputable def copyContractionSpan (q n k : ℕ) : Submodule Qbar (TensorEntries q n → Qbar) :=
  Submodule.span Qbar (Set.range (fun E (F : TensorEntries q n) =>
    equalityContraction (copyWeight (k := k) F) E))

private noncomputable def enterOnCopies (q n k : ℕ) :
    (((CopyPorts k n → Fin q) → Qbar) → Qbar) →ₗ[Qbar] (TensorEntries q n → Qbar) where
  toFun contraction F := contraction (copyWeight (k := k) F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orbitProducts_mem_copyContractionSpan {q n k : ℕ}
    (pattern : Fin k → Fin n → Fin q) :
    (fun F : TensorEntries q n => ∑ g : Equiv.Perm (Fin q), ∏ i, F (g ∘ pattern i)) ∈
      copyContractionSpan q n k := by
  let enter := enterOnCopies q n k
  have subset : equalityContractionSpan (CopyPorts k n) (Fin q) ≤
      (copyContractionSpan q n k).comap enter := by
    apply Submodule.span_le.mpr
    rintro _ ⟨E, rfl⟩
    exact Submodule.subset_span ⟨E, rfl⟩
  exact subset (orbitSum_mem_equalityContractionSpan (fun p : CopyPorts k n => pattern p.1 p.2))

/-- Every homogeneous colour-permutation invariant has a linear expression
in equality closures with coefficients independent of the input tensor. -/
theorem homogeneousInvariant_mem_copyContractionSpan {q n k : ℕ}
    (P : MvPolynomial (Fin n → Fin q) Qbar) (homogeneous : P.IsHomogeneous k)
    (invariant : ∀ (g : Equiv.Perm (Fin q)) (F : TensorEntries q n),
      MvPolynomial.eval (fun a => F (g ∘ a)) P = MvPolynomial.eval F P) :
    (fun F : TensorEntries q n => MvPolynomial.eval F P) ∈ copyContractionSpan q n k := by
  let A := Fin n → Fin q
  let basis : Module.Basis A Qbar (TensorEntries q n) := Pi.basisFun Qbar A
  let L := TraceInvariants.polynomialPolarization basis P homogeneous
  let coefficient (t : Fin k → A) : Qbar := L (basis ∘ t)
  let orbit (t : Fin k → A) (F : TensorEntries q n) :=
    ∑ g : Equiv.Perm (Fin q), ∏ i, F (g ∘ t i)
  have expanded (F : TensorEntries q n) :
      MvPolynomial.eval F P = ∑ t : Fin k → A, coefficient t * ∏ i, F (t i) := by
    have reconstruct : (∑ a : A, F a • basis a) = F := by
      simpa only [basis, Pi.basisFun_repr] using basis.sum_repr F
    calc
      _ = L (fun _ => F) := by
        dsimp only [L]
        rw [TraceInvariants.polynomialPolarization_diagonal]
        congr 1
      _ = _ := by
        rw [show (fun _ : Fin k => F) = fun _ => ∑ a : A, F a • basis a from funext fun _ => reconstruct.symm,
          MultilinearMap.map_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [MultilinearMap.map_smul_univ]
        exact mul_comm _ _
  let size : Qbar := Fintype.card (Equiv.Perm (Fin q))
  have positive : size ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have exactExpansion (F : TensorEntries q n) : MvPolynomial.eval F P =
      size⁻¹ * ∑ t : Fin k → A, coefficient t * orbit t F := by
    calc
      _ = size⁻¹ * ∑ g : Equiv.Perm (Fin q), MvPolynomial.eval (fun a => F (g ∘ a)) P := by
        simp only [invariant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ positive, one_mul]
      _ = _ := by
        simp_rw [expanded]
        rw [Finset.sum_comm]
        simp_rw [orbit, Finset.mul_sum]
  let term (t : Fin k → A) : TensorEntries q n → Qbar := coefficient t • orbit t
  have funEq : (fun F : TensorEntries q n => MvPolynomial.eval F P) =
      size⁻¹ • ∑ t, term t := by
    funext F
    simpa only [term, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using exactExpansion F
  rw [funEq]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (orbitProducts_mem_copyContractionSpan t)

end Undec.SingleConstraint
