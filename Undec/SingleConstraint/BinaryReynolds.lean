module

public import Undec.SingleConstraint.BinaryTransvectionPaths
public import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

/-! The invariant lift of a polynomial that separates a binary orbit from zero. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type} [Field K]

private abbrev BinarySlTwo (K : Type) [Field K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

private noncomputable def binaryPolynomialLieDerivation (n : ℕ) :
    BinarySlTwo K →ₗ⁅K⁆ Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K) :=
  matrixDerivation.comp ((binaryCoefficientLieMatrix n).comp (LieAlgebra.SpecialLinear.sl (Fin 2) K).incl)

private theorem constantCoeff_matrixDerivation {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ K) (p : MvPolynomial σ K) : (matrixDerivation A p).constantCoeff = 0 := by
  rw [← eval_zero, ← aeval_eq_eval]
  induction p using MvPolynomial.induction_on with
  | C r =>
      change aeval (0 : σ → K) (matrixDerivation A (algebraMap K (MvPolynomial σ K) r)) = 0
      rw [Derivation.map_algebraMap, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq, zero_add]
  | mul_X p i hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp

private noncomputable def boundedOrbitVanishing {n : ℕ} (p : BinaryForm K n) (m : ℕ) :
    Submodule K (MvPolynomial (Fin (n + 1)) K) :=
  restrictTotalDegree _ K m ⊓ ⨅ g : Matrix.SpecialLinearGroup (Fin 2) K,
    LinearMap.ker (aeval (binaryCoefficients n (binaryRepresentation n g p))).toLinearMap

private theorem mem_boundedOrbitVanishing {n : ℕ} (p : BinaryForm K n) (m : ℕ)
    (q : MvPolynomial (Fin (n + 1)) K) :
    q ∈ boundedOrbitVanishing p m ↔ q.totalDegree ≤ m ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
        aeval (binaryCoefficients n (binaryRepresentation n g p)) q = 0 := by
  simp only [boundedOrbitVanishing, Submodule.mem_inf, mem_restrictTotalDegree, Submodule.mem_iInf,
    LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem boundedOrbitVanishing_stable [Infinite K] {n : ℕ} (p : BinaryForm K n) (m : ℕ)
    (a : BinarySlTwo K) (q : MvPolynomial (Fin (n + 1)) K) (hq : q ∈ boundedOrbitVanishing p m) :
    binaryPolynomialLieDerivation n a q ∈ boundedOrbitVanishing p m := by
  let W := boundedOrbitVanishing p m
  let D : BinarySlTwo K →ₗ⁅K⁆ _ := binaryPolynomialLieDerivation n
  have generator (i j : Fin 2) (h : i ≠ j) {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ W) :
      D (LieAlgebra.SpecialLinear.single i j h 1) f ∈ W := by
    obtain ⟨degree, onOrbit⟩ := (mem_boundedOrbitVanishing p m f).mp hf
    apply (mem_boundedOrbitVanishing p m _).mpr
    change (matrixDerivation (binaryCoefficientLieMatrix n (Matrix.single i j 1)) f).totalDegree ≤ m ∧ _
    refine ⟨(matrixDerivation_totalDegree_le _ _).trans degree, ?_⟩
    intro g
    let v := binaryRepresentation n g p
    have allZero : polynomialTransvectionPath f v i j = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro t
      rw [polynomialTransvectionPath_eval f v h]
      simpa only [map_mul, Module.End.mul_apply] using
        onOrbit ((Matrix.SpecialLinearGroup.transvection h t)⁻¹ * g)
    exact (polynomialTransvectionPath_first f v i j).symm.trans (by rw [allZero, Polynomial.coeff_zero])
  let e : BinarySlTwo K := LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1
  let f : BinarySlTwo K := LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1
  have hs : a ∈ (TauCeti.isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).toLieSubalgebra K := by
    rw [TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top]
    exact LieSubalgebra.mem_top _
  obtain ⟨x, y, z, eq⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hs
  change a = x • e + y • f + z • ⁅e, f⁆ at eq
  have commutator : D ⁅e, f⁆ q ∈ W := by
    rw [LieHom.map_lie, Derivation.commutator_apply]
    exact W.sub_mem (generator 0 1 zero_ne_one (generator 1 0 one_ne_zero hq))
      (generator 1 0 one_ne_zero (generator 0 1 zero_ne_one hq))
  change D a q ∈ W
  rw [eq, map_add, map_add, map_smul, map_smul, map_smul, Derivation.add_apply, Derivation.add_apply,
    Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply]
  exact W.add_mem (W.add_mem (W.smul_mem x (generator 0 1 zero_ne_one hq))
    (W.smul_mem y (generator 1 0 one_ne_zero hq))) (W.smul_mem z commutator)

set_option maxHeartbeats 650000 in
/-- A polynomial that vanishes on an orbit can be lifted to an invariant
with the same constant term in the same total degree filtration. -/
theorem exists_invariantOrbitSeparator [CharZero K] [IsAlgClosed K] {n m : ℕ}
    (p : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K)
    (degree : q.totalDegree ≤ m)
    (vanishes : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
      aeval (binaryCoefficients n (binaryRepresentation n g p)) q = 0) :
    ∃ r : MvPolynomial (Fin (n + 1)) K, r.totalDegree ≤ m ∧ r.constantCoeff = q.constantCoeff ∧
      IsBinaryInvariant r ∧ aeval (binaryCoefficients n p) r = 0 := by
  let W := boundedOrbitVanishing p m
  let D := derivationOn (binaryPolynomialLieDerivation n) W (boundedOrbitVanishing_stable p m)
  let : LieRingModule (BinarySlTwo K) W := LieRingModule.compLieHom W D
  let : LieModule K (BinarySlTwo K) W := LieModule.compLieHom W D
  have W_finite : W ≤ restrictTotalDegree (Fin (n + 1)) K m := inf_le_left
  let : FiniteDimensional K W := Module.Finite.of_injective (Submodule.inclusion W_finite)
    (Submodule.inclusion_injective _)
  let const : W →ₗ[K] K := {
    toFun := fun f => f.val.constantCoeff
    map_add' := fun f g => map_add (constantCoeff : MvPolynomial (Fin (n + 1)) K →+* K) f.val g.val
    map_smul' := fun t f => by
      change (t • f.val).constantCoeff = t * f.val.constantCoeff
      rw [MvPolynomial.smul_eq_C_mul, map_mul, constantCoeff_C] }
  have derivative_constant (a : BinarySlTwo K) (f : W) : const ⁅a, f⁆ = 0 := by
    change (matrixDerivation (binaryCoefficientLieMatrix n a.val) f.val).constantCoeff = 0
    exact constantCoeff_matrixDerivation _ _
  let N : LieSubmodule K (BinarySlTwo K) W := {
    toSubmodule := LinearMap.ker const
    lie_mem := fun {a f} _ => (LinearMap.mem_ker).mpr (derivative_constant a f) }
  obtain ⟨U, complement⟩ := TauCeti.exists_isCompl_sl_fin_two N
  let s : W := ⟨q, (mem_boundedOrbitVanishing p m q).mpr ⟨degree, vanishes⟩⟩
  have mem : s ∈ N ⊔ U := complement.sup_eq_top ▸ LieSubmodule.mem_top s
  obtain ⟨v, hv, u, hu, contents⟩ := (LieSubmodule.mem_sup _ _ _).mp mem
  have hv_zero : const v = 0 := LinearMap.mem_ker.mp hv
  have same_const : u.val.constantCoeff = q.constantCoeff := by
    have eq := congrArg const contents
    rwa [map_add, hv_zero, zero_add] at eq
  have lie_zero (a : BinarySlTwo K) : ⁅a, u⁆ = 0 := by
    have hN : ⁅a, u⁆ ∈ N := LinearMap.mem_ker.mpr (derivative_constant a u)
    have h : ⁅a, u⁆ ∈ N ⊓ U := ⟨hN, U.lie_mem hu⟩
    rw [complement.inf_eq_bot] at h
    exact (LieSubmodule.mem_bot _).mp h
  have invariant : IsBinaryInvariant u.val := by
    apply isBinaryInvariant_of_matrixDerivation_zero
    intro i j h
    have eq := congrArg Subtype.val (lie_zero (LieAlgebra.SpecialLinear.single i j h 1))
    exact eq
  obtain ⟨bounded, zero⟩ := (mem_boundedOrbitVanishing p m u.val).mp u.property
  exact ⟨u.val, bounded, same_const, invariant, by simpa using zero 1⟩

end Undec.SingleConstraint
