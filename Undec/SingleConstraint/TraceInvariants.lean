module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
public import TauCeti.LinearAlgebra.PiTensorProduct.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.CharZero.Infinite

/-! Multilinear invariants for simultaneous conjugation, via Schur–Weyl duality. -/

@[expose] public section

open scoped Matrix Nat TensorProduct
open PiTensorProduct

namespace Undec.TraceInvariants

section TracePairing

variable (K W : Type*) [Field K] [AddCommGroup W] [Module K W]

/-- Identify an endomorphism with its linear functional under the trace pairing. -/
noncomputable def tracePair : Module.End K W →ₗ[K] Module.Dual K (Module.End K W) where
  toFun T :=
    { toFun := fun X => LinearMap.trace K W (X * T)
      map_add' := fun X Y => by rw [add_mul, map_add]
      map_smul' := fun c X => by rw [smul_mul_assoc, map_smul]; rfl }
  map_add' T U := by ext X; change LinearMap.trace K W (X * (T + U)) = _; rw [mul_add, map_add]; rfl
  map_smul' c T := by ext X; change LinearMap.trace K W (X * (c • T)) = _; rw [mul_smul_comm, map_smul]; rfl

@[simp] theorem tracePair_apply (T X : Module.End K W) : tracePair K W T X = LinearMap.trace K W (X * T) := rfl

variable [FiniteDimensional K W]

theorem tracePair_injective : Function.Injective (tracePair K W) := by
  classical
  let b := Module.Free.chooseBasis K W
  let e := LinearMap.toMatrixAlgEquiv b
  intro T U h
  apply e.injective
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro x
  have htrace := LinearMap.congr_fun h (e.symm x)
  simp only [tracePair_apply, LinearMap.trace_eq_matrix_trace K b] at htrace
  change Matrix.trace (e (e.symm x * T)) = Matrix.trace (e (e.symm x * U)) at htrace
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using htrace

/-- In finite dimension the trace pairing is perfect. -/
noncomputable def tracePairEquiv : Module.End K W ≃ₗ[K] Module.Dual K (Module.End K W) :=
  (tracePair K W).linearEquivOfInjective (tracePair_injective K W) Subspace.dual_finrank_eq.symm

@[simp] theorem tracePairEquiv_apply (T X : Module.End K W) :
    tracePairEquiv K W T X = LinearMap.trace K W (X * T) := rfl

end TracePairing

section MatrixTensor

variable (K : Type*) [Field K] {n d : ℕ}

/-- The tensor power of the column space. -/
abbrev VectorTensor (n d : ℕ) := ⨂[K] _ : Fin d, Fin n → K

/-- The tensor power of the matrix space, with matrices realized as endomorphisms. -/
abbrev MatrixTensor (n d : ℕ) := ⨂[K] _ : Fin d, Module.End K (Fin n → K)

/-- The tensor product of matrix factors acts on the tensor power of vectors. -/
noncomputable def tensorEnd (n d : ℕ) : MatrixTensor K n d ≃ₗ[K] Module.End K (VectorTensor K n d) :=
  piTensorHomEquiv K (fun _ : Fin d => Fin n → K) (fun _ : Fin d => Fin n → K)

@[simp] theorem tensorEnd_tprod (A : Fin d → Module.End K (Fin n → K)) :
    tensorEnd K n d (tprod K A) = PiTensorProduct.map A := piTensorHomEquiv_tprod A

/-- Left and right multiplication on an endomorphism space, as a linear map. -/
def sandwich {W : Type*} [AddCommGroup W] [Module K W] (u v : Module.End K W) :
    Module.End K W →ₗ[K] Module.End K W where
  toFun X := u * X * v
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

@[simp] theorem sandwich_apply {W : Type*} [AddCommGroup W] [Module K W]
    (u v X : Module.End K W) : sandwich K u v X = u * X * v := rfl

/-- Conjugation by a matrix in the general linear group. -/
def conjugate (g : GL (Fin n) K) : Module.End K (Fin n → K) →ₗ[K] Module.End K (Fin n → K) :=
  sandwich K (TauCeti.stdRep K n g) (TauCeti.stdRep K n g⁻¹)

/-- The simultaneous conjugation action on all matrix factors. -/
noncomputable def conjugateTensor (d : ℕ) (g : GL (Fin n) K) : MatrixTensor K n d →ₗ[K] MatrixTensor K n d :=
  PiTensorProduct.map (fun _ : Fin d => conjugate K g)

@[simp] theorem conjugateTensor_tprod (g : GL (Fin n) K) (A : Fin d → Module.End K (Fin n → K)) :
    conjugateTensor K d g (tprod K A) = tprod K (fun i => conjugate K g (A i)) := map_tprod _ _

private theorem tensorEnd_conjugate_tprod (g : GL (Fin n) K) (A : Fin d → Module.End K (Fin n → K)) :
    tensorEnd K n d (tprod K fun i => conjugate K g (A i)) =
      TauCeti.tensorPowerRep K n d g * PiTensorProduct.map A * TauCeti.tensorPowerRep K n d g⁻¹ := by
  rw [tensorEnd_tprod, Representation.tensorPower_apply, Representation.tensorPower_apply]
  change PiTensorProduct.map (fun i => ((TauCeti.stdRep K n g).comp (A i)).comp (TauCeti.stdRep K n g⁻¹)) = _
  simp only [PiTensorProduct.map_comp, Module.End.mul_eq_comp]

/-- The trace functional obtained by permuting the vector tensor factors. -/
noncomputable def permutationTrace (σ : Equiv.Perm (Fin d)) : MatrixTensor K n d →ₗ[K] K :=
  (tracePair K (VectorTensor K n d) (TauCeti.permTensorAction K n d σ)).comp (tensorEnd K n d).toLinearMap

theorem permutationTrace_tprod (σ : Equiv.Perm (Fin d)) (A : Fin d → Module.End K (Fin n → K)) :
    permutationTrace (n := n) K σ (tprod K A) =
      LinearMap.trace K (VectorTensor K n d) (PiTensorProduct.map A * TauCeti.permTensorAction K n d σ) := by
  simp only [permutationTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, tensorEnd_tprod, tracePair_apply]

open scoped Classical in
/-- A permutation trace is the product of the word traces along its cycles. -/
theorem permutationTrace_cycles (σ : Equiv.Perm (Fin d)) (A : Fin d → Module.End K (Fin n → K)) :
    permutationTrace (n := n) K σ (tprod K A) =
      ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin d),
        LinearMap.trace K (Fin n → K)
          (List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) => A ((σ⁻¹ ^ t.val) ω.out)).prod := by
  rw [permutationTrace_tprod, TauCeti.permTensorAction_def, PiTensorProduct.reindexRepresentation_apply]
  exact LinearMap.trace_piTensorProduct_map_comp_reindex A σ

section Span

variable [CharZero K]

/-- Every linear invariant on the tensor power of the matrix space is a linear
combination of permutation traces. Checking invariance on pure tensors suffices. -/
theorem linearInvariant_eq_sum_permutationTrace (form : MatrixTensor K n d →ₗ[K] K)
    (invariant : ∀ (g : GL (Fin n) K) (A : Fin d → Module.End K (Fin n → K)),
      form (tprod K (fun i => conjugate K g (A i))) = form (tprod K A)) :
    ∃ c : Equiv.Perm (Fin d) → K, ∀ x : MatrixTensor K n d,
      form x = ∑ σ, c σ * permutationTrace (n := n) K σ x := by
  let E := tensorEnd K n d
  let W := VectorTensor K n d
  let F : Module.End K W →ₗ[K] K := form.comp E.symm.toLinearMap
  let T : Module.End K W := (tracePairEquiv K W).symm F
  have trace_eq (X : Module.End K W) : LinearMap.trace K W (X * T) = F X := by
    have h := (tracePairEquiv K W).apply_symm_apply F
    exact LinearMap.congr_fun h X
  have commute (g : GL (Fin n) K) : Commute T (TauCeti.tensorPowerRep K n d g) := by
    let u := TauCeti.tensorPowerRep K n d g
    let v := TauCeti.tensorPowerRep K n d g⁻¹
    have uv : u * v = 1 := by
      change TauCeti.tensorPowerRep K n d g * TauCeti.tensorPowerRep K n d g⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    have F_invariant (X : Module.End K W) : F (u * X * v) = F X := by
      have h : (F.comp (sandwich K u v)).comp E.toLinearMap = F.comp E.toLinearMap := by
        apply PiTensorProduct.ext
        ext A
        change F (u * E (tprod K A) * v) = F (E (tprod K A))
        have hg : u * E (tprod K A) * v = E (tprod K fun i => conjugate K g (A i)) := by
          rw [show E (tprod K A) = PiTensorProduct.map A from tensorEnd_tprod K A]
          exact (tensorEnd_conjugate_tprod K g A).symm
        rw [hg]
        simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
          using invariant g A
      have hx := LinearMap.congr_fun h (E.symm X)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, sandwich_apply]
        using hx
    have hconj : v * T * u = T := by
      apply tracePair_injective K W
      ext X
      calc
        LinearMap.trace K W (X * (v * T * u)) = LinearMap.trace K W ((X * v * T) * u) := by
          simp only [mul_assoc]
        _ = LinearMap.trace K W (u * (X * v * T)) := LinearMap.trace_mul_comm _ _ _
        _ = LinearMap.trace K W ((u * X * v) * T) := by simp only [mul_assoc]
        _ = F (u * X * v) := trace_eq _
        _ = F X := F_invariant X
        _ = LinearMap.trace K W (X * T) := (trace_eq X).symm
    calc
      T * u = (u * v) * T * u := by rw [uv, one_mul]
      _ = u * (v * T * u) := by simp only [mul_assoc]
      _ = u * T := by rw [hconj]
  let : NeZero (d ! : K) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  obtain ⟨a, ha⟩ := (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep T).mpr commute
  refine ⟨a.coeff, fun x => ?_⟩
  calc
    form x = LinearMap.trace K W (E x * T) := by
      rw [trace_eq]
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [← ha, TauCeti.permTensorActionAlgHom_def]
      change LinearMap.trace K W (E x * (TauCeti.permTensorAction K n d).asAlgebraHom a) = _
      rw [Representation.asAlgebraHom_eq_sum, Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul, smul_eq_mul, permutationTrace, LinearMap.comp_apply,
        LinearEquiv.coe_coe, tracePair_apply, E]
      rfl

/-- Multilinear Procesi for simultaneously conjugated matrices. -/
theorem multilinearInvariant_eq_sum_permutationTrace
    (form : MultilinearMap K (fun _ : Fin d => Module.End K (Fin n → K)) K)
    (invariant : ∀ (g : GL (Fin n) K) (A : Fin d → Module.End K (Fin n → K)),
      form (fun i => conjugate K g (A i)) = form A) :
    ∃ c : Equiv.Perm (Fin d) → K, ∀ A : Fin d → Module.End K (Fin n → K),
      form A = ∑ σ, c σ * permutationTrace (n := n) K σ (tprod K A) := by
  obtain ⟨c, hc⟩ := linearInvariant_eq_sum_permutationTrace K (lift form)
    (fun g A => by simpa only [lift.tprod] using invariant g A)
  exact ⟨c, fun A => by simpa only [lift.tprod] using hc (tprod K A)⟩

end Span

end MatrixTensor

end Undec.TraceInvariants
