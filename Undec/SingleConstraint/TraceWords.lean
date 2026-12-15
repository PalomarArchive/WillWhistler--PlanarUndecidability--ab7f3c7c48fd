module

public import Undec.SingleConstraint.PauliTensor
public import Undec.SingleConstraint.TraceInvariantsRestitution
public import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-! The permutation traces on Fourier tensors, expanded into the Pauli cycle words. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators TensorProduct
open Function
open TraceInvariants

abbrev TraceCycle {w : ℕ} (σ : Equiv.Perm (Fin w)) :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin w)

noncomputable def cycleWidth {w : ℕ} {σ : Equiv.Perm (Fin w)} (c : TraceCycle σ) : ℕ :=
  minimalPeriod (σ • ·) c.out

noncomputable def cycleSlots {w : ℕ} (σ : Equiv.Perm (Fin w)) : (Σ c : TraceCycle σ, Fin (cycleWidth c)) ≃ Fin w :=
  σ.orbitElemEquiv

theorem cycleWidth_pos {w : ℕ} {σ : Equiv.Perm (Fin w)} (c : TraceCycle σ) : 0 < cycleWidth c :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts c.out)

/-- The inverse permutation trace uses the forward word in each cycle. -/
theorem permutationTrace_inverse_cycles {w : ℕ} (σ : Equiv.Perm (Fin w))
    (A : Fin w → Module.End Qbar (Fin 2 → Qbar)) :
    permutationTrace (n := 2) Qbar σ⁻¹ (PiTensorProduct.tprod Qbar A) =
      ∏ c : TraceCycle σ, LinearMap.trace Qbar (Fin 2 → Qbar)
        (List.ofFn fun j => A (cycleSlots σ ⟨c, j⟩)).prod := by
  rw [permutationTrace_tprod, TauCeti.permTensorAction_def, PiTensorProduct.reindexRepresentation_apply]
  rw [Module.End.mul_eq_comp, LinearMap.trace_piTensorProduct_map_comp_reindex_inv A σ]
  refine Finset.prod_congr rfl fun c _ => ?_
  congr 2
  apply congrArg List.ofFn
  funext i
  exact congrArg A (Equiv.Perm.orbitElemEquiv_apply σ c i).symm

noncomputable def cyclePauliWord {k n : ℕ} (σ : Equiv.Perm (Fin (k * n)))
    (a : Fin k → FourTuple n) (c : TraceCycle σ) : FourTuple (cycleWidth c) :=
  fun j =>
    let ij := finProdFinEquiv.symm (cycleSlots σ ⟨c, j⟩)
    a ij.1 ij.2

noncomputable def cyclePauliValue {k n : ℕ} (σ : Equiv.Perm (Fin (k * n)))
    (a : Fin k → FourTuple n) (c : TraceCycle σ) : Qbar :=
  if totalKleinDegree (cyclePauliWord σ a c) = 0 then 2 * twistPhase (cyclePauliWord σ a c) else 0

/-- The Fourier sum for a rectangle of tensor copies and a cyclic trace at each
permutation orbit. The slots in each orbit follow the trace order. -/
theorem groupedTrace_pauli (F : Signature Qbar 4) {k : ℕ} (σ : Equiv.Perm (Fin (k * F.arity))) :
    groupedTrace (n := 2) Qbar σ⁻¹ (fun _ => flatTensor F) =
      ∑ a : Fin k → FourTuple F.arity,
        (∏ i, kleinLettering.coefficient F (a i) * twistPhase (a i)) *
          ∏ c : TraceCycle σ, cyclePauliValue σ a c := by
  let A (a : FourTuple F.arity) := PiTensorProduct.tprod Qbar fun i => pauliBasis (a i)
  let weight (a : FourTuple F.arity) := kleinLettering.coefficient F a * twistPhase a
  rw [show (fun _ : Fin k => flatTensor F) = fun _ => ∑ a, weight a • A a from
    funext fun _ => flatTensor_expansion F]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, weight (a i)) * groupedTrace (n := 2) Qbar σ⁻¹ (fun i => A (a i)) = _
  rw [groupedTrace_tprod Qbar, permutationTrace_inverse_cycles]
  congr 1
  exact Finset.prod_congr rfl fun c _ => trace_pauliBasis_word _

end Undec.SingleConstraint
