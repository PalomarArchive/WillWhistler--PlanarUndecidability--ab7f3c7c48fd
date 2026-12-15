module

public import Undec.SingleConstraint.DeterminantTensors
public import Mathlib.GroupTheory.Perm.Sign

/-! Determinant contractions and symmetric tensors of columns. -/

@[expose] public section

open scoped Matrix TensorProduct
open PiTensorProduct TensorProduct

namespace Undec.TraceInvariants

variable (K : Type*) [Field K]

/-- The determinant as a linear functional on the tensor of two columns. -/
def columnDeterminant : ColumnTensor K 2 →ₗ[K] K :=
  (TensorProduct.lift (determinantDual K)).comp (columnTensorPair K).toLinearMap

@[simp] theorem columnDeterminant_tprod (A : Fin 2 → Column K) :
    columnDeterminant K (tprod K A) = determinantDual K (A 0) (A 1) := by
  simp [columnDeterminant]

/-- Contract the last two factors against the determinant. -/
def contractLast (k : ℕ) : ColumnTensor K (k + 2) →ₗ[K] ColumnTensor K k :=
  (TensorProduct.rid K (ColumnTensor K k)).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (columnDeterminant K)).comp
      (appendTensorEquiv K (Column K) k 2).symm.toLinearMap)

@[simp] theorem contractLast_tprod (k : ℕ) (A : Fin (k + 2) → Column K) :
    contractLast K k (tprod K A) =
      determinantDual K (A (Fin.natAdd k 0)) (A (Fin.natAdd k 1)) • tprod K (A ∘ Fin.castAdd 2) := by
  simp only [contractLast, LinearMap.comp_apply, LinearEquiv.coe_coe, appendTensorEquiv_symm_tprod,
    TensorProduct.map_tmul, LinearMap.id_apply, columnDeterminant_tprod, Function.comp_apply, TensorProduct.rid_tmul]

/-- Determinant contraction commutes with the determinant-one action. -/
theorem contractLast_special (k : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K) (Y : ColumnTensor K (k + 2)) :
    contractLast K k (specialColumns K (k + 2) g Y) = specialColumns K k g (contractLast K k Y) := by
  have h : (contractLast K k).comp (specialColumns K (k + 2) g) = (specialColumns K k g).comp (contractLast K k) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    simp only [specialColumns, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      map_tprod, contractLast_tprod, determinantDual_special, LinearMap.map_smul, Function.comp_apply]
    rfl
  exact LinearMap.congr_fun h Y

/-- The action of permutations of column tensor slots. -/
noncomputable abbrev columnPermutation (k : ℕ) :
    Equiv.Perm (Fin k) →* Module.End K (ColumnTensor K k) :=
  PiTensorProduct.reindexRepresentation K (Column K) (Fin k)

@[simp] theorem columnPermutation_tprod (k : ℕ) (σ : Equiv.Perm (Fin k)) (A : Fin k → Column K) :
    columnPermutation K k σ (tprod K A) = tprod K (A ∘ σ.symm) := by
  rw [columnPermutation, PiTensorProduct.reindexRepresentation_apply]
  exact reindex_tprod σ A

/-- Factor permutations and the diagonal determinant-one action commute. -/
theorem columnPermutation_special (k : ℕ) (σ : Equiv.Perm (Fin k)) (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (Y : ColumnTensor K k) : columnPermutation K k σ (specialColumns K k g Y) =
      specialColumns K k g (columnPermutation K k σ Y) :=
  LinearMap.congr_fun (PiTensorProduct.commute_reindexRepresentation_map K (Column K) (Fin k) σ
    (specialStandard K g)).eq Y

/-- The basic alternating tensor of two columns. -/
def alternatingTensor : ColumnTensor K 2 :=
  tprod K ![(Pi.single 0 1 : Column K), Pi.single 1 1] -
    tprod K ![(Pi.single 1 1 : Column K), Pi.single 0 1]

omit [Field K] in
private theorem swapped_pair (x y : Column K) :
    (![x, y] : Fin 2 → Column K) ∘ (Equiv.swap 0 1).symm = ![y, x] := by
  funext i
  fin_cases i <;> rfl

/-- The difference under exchanging two columns is its determinant times the basic alternating tensor. -/
theorem antisymmetrize_pair :
    (1 : Module.End K (ColumnTensor K 2)) - columnPermutation K 2 (Equiv.swap 0 1) =
      (columnDeterminant K).smulRight (alternatingTensor K) := by
  apply (TauCeti.tensorPowerBasis K 2 2).ext
  intro p
  rw [TauCeti.tensorPowerBasis_apply]
  have hcoords : (fun i => Pi.single (p i) (1 : K)) = ![Pi.single (p 0) 1, Pi.single (p 1) 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoords]
  simp only [LinearMap.sub_apply, Module.End.one_apply, columnPermutation_tprod, swapped_pair,
    LinearMap.smulRight_apply, columnDeterminant_tprod, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize p 0 = i
  generalize p 1 = j
  fin_cases i <;> fin_cases j <;> simp [alternatingTensor, neg_smul, neg_sub]

private def lastSwap (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.swap (Fin.natAdd k 0) (Fin.natAdd k 1)

private theorem lastSwap_left (k : ℕ) (i : Fin k) :
    (lastSwap k).symm (Fin.castAdd 2 i) = Fin.castAdd 2 i := by
  simp only [lastSwap, Equiv.symm_swap]
  apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
    have he := congrArg Fin.val h <;> simp at he <;> omega

private theorem lastSwap_right (k : ℕ) (i : Fin 2) :
    (lastSwap k).symm (Fin.natAdd k i) = Fin.natAdd k ((Equiv.swap 0 1).symm i) := by
  fin_cases i
  · change (Equiv.swap (Fin.natAdd k 0) (Fin.natAdd k 1)).symm (Fin.natAdd k 0) = Fin.natAdd k 1
    simp
  · change (Equiv.swap (Fin.natAdd k 0) (Fin.natAdd k 1)).symm (Fin.natAdd k 1) = Fin.natAdd k 0
    simp

private theorem split_lastSwap (k : ℕ) (Y : ColumnTensor K (k + 2)) :
    (appendTensorEquiv K (Column K) k 2).symm (columnPermutation K (k + 2) (lastSwap k) Y) =
      TensorProduct.map LinearMap.id (columnPermutation K 2 (Equiv.swap 0 1))
        ((appendTensorEquiv K (Column K) k 2).symm Y) := by
  let E := appendTensorEquiv K (Column K) k 2
  have h : E.symm.toLinearMap.comp (columnPermutation K (k + 2) (lastSwap k)) =
      (TensorProduct.map LinearMap.id (columnPermutation K 2 (Equiv.swap 0 1))).comp E.symm.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, E,
      columnPermutation_tprod, appendTensorEquiv_symm_tprod, TensorProduct.map_tmul, LinearMap.id_apply]
    have hleft : (A ∘ (lastSwap k).symm) ∘ Fin.castAdd 2 = A ∘ Fin.castAdd 2 := by
      funext i
      exact congrArg A (lastSwap_left k i)
    have hright : (A ∘ (lastSwap k).symm) ∘ Fin.natAdd k =
        (A ∘ Fin.natAdd k) ∘ (Equiv.swap 0 1).symm := by
      funext i
      exact congrArg A (lastSwap_right k i)
    rw [hleft, hright]
  exact LinearMap.congr_fun h Y

private theorem map_antisymmetrize (k : ℕ) :
    TensorProduct.map (LinearMap.id : ColumnTensor K k →ₗ[K] ColumnTensor K k)
      ((1 : Module.End K (ColumnTensor K 2)) - columnPermutation K 2 (Equiv.swap 0 1)) +
      TensorProduct.map (LinearMap.id : Module.End K (ColumnTensor K k))
        (columnPermutation K 2 (Equiv.swap 0 1)) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.sub_apply, Module.End.one_apply, ← TensorProduct.tmul_add, sub_add_cancel]

private theorem lastSwap_fixed_of_contract_zero (k : ℕ) (Y : ColumnTensor K (k + 2))
    (h : contractLast K k Y = 0) : columnPermutation K (k + 2) (lastSwap k) Y = Y := by
  let E := appendTensorEquiv K (Column K) k 2
  let z := E.symm Y
  have hz : TensorProduct.map LinearMap.id (columnDeterminant K) z = 0 := by
    apply (TensorProduct.rid K (ColumnTensor K k)).injective
    exact h.trans (map_zero _).symm
  let wedge : K →ₗ[K] ColumnTensor K 2 := (LinearMap.id : K →ₗ[K] K).smulRight (alternatingTensor K)
  have fac : (columnDeterminant K).smulRight (alternatingTensor K) = wedge.comp (columnDeterminant K) := rfl
  have zero : TensorProduct.map LinearMap.id
      ((1 : Module.End K (ColumnTensor K 2)) - columnPermutation K 2 (Equiv.swap 0 1)) z = 0 := by
    rw [antisymmetrize_pair, fac, ← LinearMap.id_comp (LinearMap.id : ColumnTensor K k →ₗ[K] ColumnTensor K k),
      TensorProduct.map_comp, LinearMap.comp_apply, hz, map_zero]
  have hzfixed := LinearMap.congr_fun (map_antisymmetrize K k) z
  simp only [LinearMap.add_apply, zero, zero_add, LinearMap.id_apply] at hzfixed
  apply E.symm.injective
  exact (split_lastSwap K k Y).trans hzfixed

private theorem move_to_last (k : ℕ) (i j : Fin (k + 2)) (hij : i ≠ j) :
    ∃ ρ : Equiv.Perm (Fin (k + 2)), ρ i = Fin.natAdd k 0 ∧ ρ j = Fin.natAdd k 1 := by
  let a : Fin (k + 2) := Fin.natAdd k 0
  let b : Fin (k + 2) := Fin.natAdd k 1
  let p := Equiv.swap i a
  have hpi : p i = a := Equiv.swap_apply_left _ _
  have hpj : p j ≠ a := fun h => hij (p.injective (hpi.trans h.symm))
  have hab : a ≠ b := fun h => by have he := congrArg Fin.val h; simp [a, b] at he
  refine ⟨p.trans (Equiv.swap (p j) b), ?_, ?_⟩
  · change Equiv.swap (p j) b (p i) = a
    rw [hpi, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpj) hab]
  · exact Equiv.swap_apply_left _ _

/-- A tensor whose determinant contractions all vanish is symmetric. -/
theorem symmetric_of_all_contract_zero (k : ℕ) (Y : ColumnTensor K (k + 2))
    (h : ∀ ρ : Equiv.Perm (Fin (k + 2)), contractLast K k (columnPermutation K (k + 2) ρ Y) = 0) :
    ∀ σ : Equiv.Perm (Fin (k + 2)), columnPermutation K (k + 2) σ Y = Y := by
  let act := columnPermutation K (k + 2)
  have swap_fixed (i j : Fin (k + 2)) (hij : i ≠ j) : act (Equiv.swap i j) Y = Y := by
    obtain ⟨ρ, hi, hj⟩ := move_to_last k i j hij
    have hinjective : Function.Injective (act ρ) := by
      change Function.Injective (columnPermutation K (k + 2) ρ)
      rw [columnPermutation, PiTensorProduct.reindexRepresentation_apply]
      exact (PiTensorProduct.reindex K (fun _ : Fin (k + 2) => Column K) ρ).injective
    apply hinjective
    have hperm : ρ * Equiv.swap i j = lastSwap k * ρ := by
      simpa only [lastSwap, hi, hj] using Equiv.mul_swap_eq_swap_mul ρ i j
    change (act ρ * act (Equiv.swap i j)) Y = act ρ Y
    rw [← map_mul, hperm, map_mul]
    exact lastSwap_fixed_of_contract_zero K k (act ρ Y) (h ρ)
  intro σ
  refine σ.swap_induction_on ?_ (fun τ i j hij ih => ?_)
  · rw [map_one, Module.End.one_apply]
  · rw [map_mul, Module.End.mul_apply, ih]
    exact swap_fixed i j hij

/-- Repeated determinant contractions extract a nonzero symmetric tensor in an even degree. -/
theorem exists_nonzero_symmetric_contraction (n : ℕ) (Y : ColumnTensor K (2 * n)) (hne : Y ≠ 0) :
    ∃ j ≤ n, ∃ f : ColumnTensor K (2 * n) →ₗ[K] ColumnTensor K (2 * j), f Y ≠ 0 ∧
      (∀ σ : Equiv.Perm (Fin (2 * j)), columnPermutation K (2 * j) σ (f Y) = f Y) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) X,
        f (specialColumns K (2 * n) g X) = specialColumns K (2 * j) g (f X)) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, LinearMap.id, hne, ?_, fun _ _ => rfl⟩
    intro σ
    have hσ : σ = 1 := by
      apply Equiv.ext
      intro i
      exact Fin.elim0 i
    rw [hσ, map_one, Module.End.one_apply]
  | succ n ih =>
    by_cases h : ∀ ρ : Equiv.Perm (Fin (2 * n + 2)),
        contractLast K (2 * n) (columnPermutation K (2 * n + 2) ρ Y) = 0
    · exact ⟨n + 1, le_rfl, LinearMap.id, hne, symmetric_of_all_contract_zero K (2 * n) Y h,
        fun _ _ => rfl⟩
    · obtain ⟨ρ, hρ⟩ := not_forall.mp h
      let first := (contractLast K (2 * n)).comp (columnPermutation K (2 * n + 2) ρ)
      obtain ⟨j, hj, f, fnz, fsym, fequiv⟩ := ih (first Y) hρ
      refine ⟨j, hj.trans (Nat.le_succ _), f.comp first, fnz, fsym, ?_⟩
      intro g X
      change f (contractLast K (2 * n) (columnPermutation K (2 * n + 2) ρ
        (specialColumns K (2 * n + 2) g X))) = _
      rw [columnPermutation_special, contractLast_special, fequiv]
      rfl

end Undec.TraceInvariants
