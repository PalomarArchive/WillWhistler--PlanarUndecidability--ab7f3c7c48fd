module

public import Undec.Core.Holant.Bridge.PottsGeometricQueryMachine

/-!
# Geometric Potts moments in a fixed number field

The rational spin-polynomial identity transports through the canonical
rational algebra map of any fixed presentation. The physical node list
is the powers of two in that field. This theorem supplies the exact
moment equation from a weaker, recognizable geometric-temperature
value equation for an actual planar query writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

variable {d : ℕ} (P : Presentation d)

/-- Geometric nodes in the target's fixed coefficient field. -/
noncomputable def pottsFieldGeometricNodes
    (input : PlanarPottsInput) : List P.K :=
  List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
    (algebraMap ℚ P.K) ((2 : ℚ) ^ i.val))

/-- The spin-polynomial coefficient at each physical node. -/
noncomputable def pottsFieldGeometricCoefficients
    (input : PlanarPottsInput)
    (i : Fin (pottsFieldGeometricNodes P input).length) : P.K :=
  (algebraMap ℚ P.K)
    (((planarPottsPolynomial input).coeff i.val : ℤ) : ℚ)

theorem pottsFieldGeometricNodes_length
    (input : PlanarPottsInput) :
    (pottsFieldGeometricNodes P input).length =
      planarPottsWordSampleCount input := by
  simp [pottsFieldGeometricNodes]

theorem pottsFieldGeometricNodes_nodup
    (input : PlanarPottsInput) :
    (pottsFieldGeometricNodes P input).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  have hpowers : (2 : ℚ) ^ i.val = (2 : ℚ) ^ j.val :=
    (RingHom.injective (algebraMap ℚ P.K)) hij
  exact Fin.ext ((pow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) hpowers)

/-- The field-valued geometric temperature is exactly the field-valued
power moment in the node list's order. -/
theorem pottsFieldGeometricMoment
    (input : PlanarPottsInput) (k : ℕ) :
    (algebraMap ℚ P.K)
        (planarPottsTemperatureValue (input, (2 : ℚ) ^ k)) =
      ∑ i : Fin (pottsFieldGeometricNodes P input).length,
        pottsFieldGeometricCoefficients P input i *
          ((pottsFieldGeometricNodes P input).get i) ^ k := by
  let f := algebraMap ℚ P.K
  have h := congrArg f (planarPottsWord_geometricMoment input k)
  simp only [map_sum, map_mul, map_pow] at h
  calc
    _ = ∑ i : Fin (planarPottsWordSampleCount input),
          f (((planarPottsPolynomial input).coeff i.val : ℤ) : ℚ) *
            ((f (2 : ℚ)) ^ i.val) ^ k := h
    _ = _ := by
      apply Finset.sum_equiv
        (Fin.castOrderIso
          (pottsFieldGeometricNodes_length P input).symm).toEquiv
      · simp
      · intro i _
        simp [pottsFieldGeometricNodes,
          pottsFieldGeometricCoefficients]
        rfl

/-- A certified planar query at the geometric temperature satisfies
the precise Lagrange moment equation. Only the value-realization premise
is about actual gadgets; the algebraic change of basis is proved. -/
theorem pottsFieldGeometricMoment_of_realization
    (singleQuery : PottsMomentSingleQueryProgram P)
    (hvalue : ∀ (input : PlanarPottsInput)
      (k : Fin (planarPottsWordSampleCount input)),
        planarHolantTarget P (singleQuery.run (input, k.val)) =
          (algebraMap ℚ P.K)
            (planarPottsTemperatureValue
              (input, (2 : ℚ) ^ k.val)))
    (input : PlanarPottsInput)
    (k : Fin (planarPottsWordSampleCount input)) :
    planarHolantTarget P (singleQuery.run (input, k.val)) =
      ∑ i : Fin (pottsFieldGeometricNodes P input).length,
        pottsFieldGeometricCoefficients P input i *
          ((pottsFieldGeometricNodes P input).get i) ^ k.val := by
  rw [hvalue input k]
  exact pottsFieldGeometricMoment P input k.val

end Undec.Core.Holant.Bridge
