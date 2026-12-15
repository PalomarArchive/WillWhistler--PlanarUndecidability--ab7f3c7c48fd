module

public import Undec.SingleConstraint.PlanarRouting

/-! The planar twisted crossing on four values. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

/-- The group indexing the four values in the twisted crossing. -/
abbrev Klein := ZMod 2 × ZMod 2

def kleinNumber : Fin 4 ≃ Klein := (finProdFinEquiv (m := 2) (n := 2)).symm

/-- The additive character of the group of order two, with integer values. -/
def binarySign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

def kleinCharacter (g x : Klein) : ℤ := binarySign (g.1 * x.1 + g.2 * x.2)

def crossingSign (g h : Klein) : ℤ := binarySign (g.1 * h.2 + g.2 * h.1)

def pauliSign (g h : Klein) : ℤ := binarySign (g.2 * h.1)

private def integerTwist (a : Fin 4 → Fin 4) : ℤ :=
  crossingSign (kleinNumber (a 0) + kleinNumber (a 2)) (kleinNumber (a 1) + kleinNumber (a 3))

/-- Coefficients multiplied by four, in the same partition order as the
ordinary crossing expansion. The opposite single pairs have coefficient zero. -/
def twistedCoefficient (i : Fin crossingExpansion.length) : ℤ :=
  (![1, -2, 0, -2, -2, 0, -2, 4, 4, 4, 4, 4, 4, -16] : Fin 14 → ℤ) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem integerTwist_planar : ∀ a : Fin 4 → Fin 4,
    integerTwist a = ∑ i : Fin crossingExpansion.length,
      twistedCoefficient i * partitionIndicator ℤ (crossingExpansion.get i).2 a := by
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem integerTwist_fourier : ∀ a : Fin 4 → Fin 4,
    (4 : ℤ) * integerTwist a = ∑ g : Fin 4, ∑ h : Fin 4,
      crossingSign (kleinNumber g) (kleinNumber h) *
        kleinCharacter (kleinNumber g) (kleinNumber (a 0)) * kleinCharacter (kleinNumber h) (kleinNumber (a 1)) *
        kleinCharacter (kleinNumber g) (kleinNumber (a 2)) * kleinCharacter (kleinNumber h) (kleinNumber (a 3)) := by
  decide

/-- The twisted crossing of the paper, with normalization `1/4`. -/
@[no_expose] noncomputable def twistedCrossing (a : Fin 4 → Fin 4) : Qbar := (integerTwist a : Qbar) / 4

theorem twistedCrossing_planar (a : Fin 4 → Fin 4) :
    twistedCrossing a = ∑ i : Fin crossingExpansion.length,
      ((twistedCoefficient i : Qbar) / 4) * partitionIndicator Qbar (crossingExpansion.get i).2 a := by
  have h := congrArg (Int.castRingHom Qbar) (integerTwist_planar a)
  have castPartition (part : FourPartition) :
      (Int.castRingHom Qbar) (partitionIndicator ℤ part a) = partitionIndicator Qbar part a := by
    simp [partitionIndicator, apply_ite (Int.castRingHom Qbar)]
  simp only [map_sum, map_mul, castPartition] at h
  unfold twistedCrossing
  change (Int.castRingHom Qbar) (integerTwist a) / 4 = _
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (twistedCoefficient i : Qbar) * partitionIndicator Qbar (crossingExpansion.get i).2 a / 4 = _
  ring

theorem twistedCrossing_fourier (a : Fin 4 → Fin 4) :
    twistedCrossing a = (∑ g : Fin 4, ∑ h : Fin 4,
      (crossingSign (kleinNumber g) (kleinNumber h) : Qbar) *
        kleinCharacter (kleinNumber g) (kleinNumber (a 0)) * kleinCharacter (kleinNumber h) (kleinNumber (a 1)) *
        kleinCharacter (kleinNumber g) (kleinNumber (a 2)) * kleinCharacter (kleinNumber h) (kleinNumber (a 3))) / 16 := by
  have eq := congrArg (Int.castRingHom Qbar) (integerTwist_fourier a)
  have cast_apply (n : ℤ) : (Int.castRingHom Qbar) n = (n : Qbar) := rfl
  simp only [map_sum, map_mul] at eq
  simp only [cast_apply, Int.cast_ofNat] at eq
  rw [← eq, twistedCrossing]
  ring

/-- The twisted crossing has the stated linear realization by actual plane
equality gadgets. -/
theorem twistedCrossing_mem_wiringSpan :
    Matrix.of (fun row col => twistedCrossing (operatorAssignment 2 row col)) ∈ wiringSpan 4 2 := by
  let gadget (i : Fin crossingExpansion.length) : Wiring 4 2 :=
    partitionGadget Qbar 4 (crossingExpansion.get i) (List.get_mem _ i)
  have expansion : Matrix.of (fun row col => twistedCrossing (operatorAssignment 2 row col)) =
      ∑ i : Fin crossingExpansion.length, ((twistedCoefficient i : Qbar) / 4) • (gadget i).operatorMatrix := by
    ext row column
    rw [Matrix.sum_apply]
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, operatorMatrix_apply, gadget, partitionGadget_value] using
      twistedCrossing_planar (operatorAssignment 2 row column)
  rw [expansion]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨gadget i, .block (crossingExpansion.get i) (List.get_mem _ i), rfl⟩)

end Undec.SingleConstraint
