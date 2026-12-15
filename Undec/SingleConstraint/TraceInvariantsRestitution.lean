module

public import Undec.SingleConstraint.TraceInvariants
public import Undec.SingleConstraint.TraceInvariantsPolarization
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Homogeneous invariants on tensor powers of the matrix space as trace forms. -/

@[expose] public section

open scoped Matrix TensorProduct
open Module PiTensorProduct

namespace Undec.TraceInvariants

section Regroup

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Module.Free K V]

/-- The correspondence between the flattened and grouped rectangular index families. -/
def regroupIndices (k l : ℕ) (I : Type*) : (Fin (k * l) → I) ≃ (Fin k → Fin l → I) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- Regroup a tensor on a rectangle of slots into iterated tensor powers. -/
noncomputable def regroup (k l : ℕ) : (⨂[K] _ : Fin (k * l), V) ≃ₗ[K]
    (⨂[K] _ : Fin k, ⨂[K] _ : Fin l, V) :=
  let b := Module.Free.chooseBasis K V
  (Basis.piTensorProduct (fun _ : Fin (k * l) => b)).equiv
    (Basis.piTensorProduct (fun _ : Fin k => Basis.piTensorProduct (fun _ : Fin l => b)))
    (regroupIndices k l _)

/-- Regrouping a pure tensor places its factor at each rectangular slot. -/
theorem regroup_tprod (k l : ℕ) (A : Fin (k * l) → V) :
    regroup K V k l (tprod K A) = tprod K (fun j => tprod K (fun i => A (finProdFinEquiv (j, i)))) := by
  let b := Module.Free.chooseBasis K V
  let flat := Basis.piTensorProduct (fun _ : Fin (k * l) => b)
  let grouped := Basis.piTensorProduct (fun _ : Fin k => Basis.piTensorProduct (fun _ : Fin l => b))
  let e := regroupIndices k l (Module.Free.ChooseBasisIndex K V)
  apply grouped.repr.injective
  ext p
  have hrepr := grouped.repr_reindex_apply (regroup K V k l (tprod K A)) e.symm (e.symm p)
  rw [Equiv.symm_symm, Equiv.apply_symm_apply] at hrepr
  calc
    _ = ((grouped.reindex e.symm).repr (regroup K V k l (tprod K A))) (e.symm p) := hrepr.symm
    _ = flat.repr (tprod K A) (e.symm p) := by
      change (grouped.reindex e.symm).repr ((grouped.reindex e.symm).repr.symm (flat.repr (tprod K A))) _ = _
      rw [LinearEquiv.apply_symm_apply]
    _ = ∏ i, b.repr (A i) (e.symm p i) := Basis.piTensorProduct_repr_tprod_apply _ _ _
    _ = ∏ j, ∏ i, b.repr (A (finProdFinEquiv (j, i))) (p j i) := by
      rw [← Equiv.prod_comp finProdFinEquiv (fun i => b.repr (A i) (e.symm p i)), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
      simp [e, regroupIndices, Equiv.curry]
    _ = _ := by simp only [grouped, Basis.piTensorProduct_repr_tprod_apply]

end Regroup

section Restitution

variable (K : Type*) [Field K] [CharZero K] {n k l : ℕ}

/-- The permutation trace on a rectangle of matrix slots, multilinear in its rows. -/
noncomputable def groupedTrace (σ : Equiv.Perm (Fin (k * l))) :
    MultilinearMap K (fun _ : Fin k => MatrixTensor K n l) K :=
  ((permutationTrace (n := n) K σ).comp
    (regroup K (Module.End K (Fin n → K)) k l).symm.toLinearMap).compMultilinearMap (tprod K)

omit [CharZero K] in
/-- On pure rows, the grouped trace is the permutation trace of the flattened array. -/
theorem groupedTrace_tprod (σ : Equiv.Perm (Fin (k * l)))
    (A : Fin k → Fin l → Module.End K (Fin n → K)) :
    groupedTrace (n := n) K σ (fun j => tprod K (A j)) =
      permutationTrace (n := n) K σ (tprod K (fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := by
  simp only [groupedTrace, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply congrArg (permutationTrace (n := n) K σ)
  apply (regroup K (Module.End K (Fin n → K)) k l).injective
  simp only [LinearEquiv.apply_symm_apply, regroup_tprod, Equiv.symm_apply_apply]

/-- A homogeneous simultaneous-conjugation invariant is a linear combination
of the grouped permutation traces evaluated at repeated arguments. -/
theorem homogeneousInvariant_eq_sum_groupedTrace {ι : Type*}
    (b : Module.Basis ι K (MatrixTensor K n l)) (P : MvPolynomial ι K) (hP : P.IsHomogeneous k)
    (invariant : ∀ (g : GL (Fin n) K) (Y : MatrixTensor K n l),
      MvPolynomial.eval (b.repr (conjugateTensor K l g Y)) P = MvPolynomial.eval (b.repr Y) P) :
    ∃ c : Equiv.Perm (Fin (k * l)) → K, ∀ Y : MatrixTensor K n l,
      MvPolynomial.eval (b.repr Y) P = ∑ σ, c σ * groupedTrace (n := n) K σ (fun _ => Y) := by
  let form := polynomialPolarization b P hP
  let E := regroup K (Module.End K (Fin n → K)) k l
  let linear := (lift form).comp E.toLinearMap
  have inv (g : GL (Fin n) K) (A : Fin (k * l) → Module.End K (Fin n → K)) :
      linear (tprod K (fun i => conjugate K g (A i))) = linear (tprod K A) := by
    simp only [linear, LinearMap.comp_apply, LinearEquiv.coe_coe, E, regroup_tprod, lift.tprod]
    let rows (j : Fin k) := tprod K (fun i : Fin l => A (finProdFinEquiv (j, i)))
    have h : form (fun j => conjugateTensor K l g (rows j)) = form rows :=
      polynomialPolarization_invariant b P hP (conjugateTensor K l g) (invariant g) rows
    simpa only [rows, conjugateTensor_tprod] using h
  obtain ⟨c, hc⟩ := linearInvariant_eq_sum_permutationTrace K linear inv
  refine ⟨c, fun Y => ?_⟩
  have h := hc (E.symm (tprod K (fun _ => Y)))
  simpa only [linear, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, lift.tprod,
    form, polynomialPolarization_diagonal, groupedTrace, LinearMap.compMultilinearMap_apply, E] using h

/-- A nonvanishing homogeneous invariant supplies a nonvanishing grouped trace. -/
theorem exists_groupedTrace_ne_zero {ι : Type*}
    (b : Module.Basis ι K (MatrixTensor K n l)) (P : MvPolynomial ι K) (hP : P.IsHomogeneous k)
    (invariant : ∀ (g : GL (Fin n) K) (Y : MatrixTensor K n l),
      MvPolynomial.eval (b.repr (conjugateTensor K l g Y)) P = MvPolynomial.eval (b.repr Y) P)
    (Y : MatrixTensor K n l) (hne : MvPolynomial.eval (b.repr Y) P ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (k * l)), groupedTrace (n := n) K σ (fun _ => Y) ≠ 0 := by
  obtain ⟨c, hc⟩ := homogeneousInvariant_eq_sum_groupedTrace K b P hP invariant
  by_contra! h
  apply hne
  rw [hc]
  simp [h]

end Restitution

end Undec.TraceInvariants
