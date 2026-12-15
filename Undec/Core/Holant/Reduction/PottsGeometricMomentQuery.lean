module

public import Undec.Core.Holant.Problem.PottsGeometricMoments
public import Undec.Core.Holant.Problem.PottsRationalPresentation
public import Undec.Core.Holant.Reduction.FixedFieldMomentPencil
public import Undec.Core.Holant.Complexity.Structured.RationalNaturalCast

/-!
# The Potts spin polynomial through fixed-field power moments

Geometric temperatures turn the existing public-word Potts schedule
into the power moments inverted by the checked fixed-field Lagrange
program. This gives a semantic finite-query reduction to a geometric
temperature oracle. Costed public query and recovery machines, and any
realization by actual planar palette gadgets, are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact

/-- The `k`th geometric-temperature oracle response. -/
noncomputable def planarPottsGeometricTemperatureValue
    (query : PlanarPottsInput × ℕ) : ℚ :=
  planarPottsTemperatureValue (query.1, (2 : ℚ) ^ query.2)

/-- Coefficients in the exact physical order of the geometric node list. -/
noncomputable def pottsWordGeometricCoefficients
    (input : PlanarPottsInput)
    (i : Fin (pottsWordGeometricNodes input).length) : ℚ :=
  ((planarPottsPolynomial input).coeff i.val : ℤ)

theorem pottsWordGeometricNodes_length (input : PlanarPottsInput) :
    (pottsWordGeometricNodes input).length =
      planarPottsWordSampleCount input := by
  simp [pottsWordGeometricNodes]

/-- The actual geometric Potts answer is the moment equation required
by the fixed-field inverse program. -/
theorem pottsWordGeometricMoment_onNodeList
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsGeometricTemperatureValue (input, k) =
      ∑ i : Fin (pottsWordGeometricNodes input).length,
        pottsWordGeometricCoefficients input i *
          ((pottsWordGeometricNodes input).get i) ^ k := by
  unfold planarPottsGeometricTemperatureValue
  rw [planarPottsWord_geometricMoment]
  apply Finset.sum_equiv
    (Fin.castOrderIso (pottsWordGeometricNodes_length input).symm).toEquiv
  · simp
  · intro i _
    simp [pottsWordGeometricCoefficients,
      pottsWordGeometricNodes]
    rfl

/-- The recovered coefficient vector evaluates at `-1` to the named
count, with a total natural-number conversion on arbitrary rows. -/
theorem pottsWordGeometricCoefficients_recoverCount
    (input : PlanarPottsInput) :
    ((∑ i : Fin (pottsWordGeometricNodes input).length,
      pottsWordGeometricCoefficients input i *
        (-1 : ℚ) ^ i.val).num.toNat) =
      planarThreeColouringCount input := by
  have hsum :
      (∑ i : Fin (pottsWordGeometricNodes input).length,
        pottsWordGeometricCoefficients input i *
          (-1 : ℚ) ^ i.val) =
        (planarThreeColouringCount input : ℚ) := by
    rw [← planarPottsWord_coefficients_eval_neg_one input]
    apply Finset.sum_equiv
      (Fin.castOrderIso (pottsWordGeometricNodes_length input)).toEquiv
    · simp
    · intro i _
      simp [pottsWordGeometricCoefficients]
  rw [hsum]
  simp

/-- Semantic finite-query interpolation at geometric temperatures.
Its oracle query labels remain the input-paid exponent indices. -/
noncomputable def pottsWordCoefficientPost
    (coefficients : List ℚ) : ℕ :=
  ((coefficients.mapIdx (fun i value =>
    value * (-1 : ℚ) ^ i)).sum).num.toNat

theorem pottsWordCoefficientPost_ofFn_generic
    {n : ℕ} (coefficients : Fin n → ℚ) :
    pottsWordCoefficientPost (List.ofFn coefficients) =
      ((∑ i : Fin n,
        coefficients i * (-1 : ℚ) ^ i.val).num.toNat) := by
  simp [pottsWordCoefficientPost, List.mapIdx_eq_ofFn,
    Fin.sum_ofFn]

theorem pottsWordCoefficientPost_ofFn
    (input : PlanarPottsInput) :
    pottsWordCoefficientPost
        (List.ofFn (pottsWordGeometricCoefficients input)) =
      planarThreeColouringCount input := by
  rw [pottsWordCoefficientPost_ofFn_generic]
  exact pottsWordGeometricCoefficients_recoverCount input

noncomputable def planarThreeColouringToGeometricPottsMoment :
    FiniteQuery planarThreeColouringCount
      planarPottsGeometricTemperatureValue where
  queries input :=
    (List.range (pottsWordGeometricNodes input).length).map
      (fun k => (input, k))
  recover input answers :=
    pottsWordCoefficientPost
      (Potts.rationalPottsPresentation.lagrangeRecoveryVectorProgram.run
        (pottsWordGeometricNodes input, answers))
  correct input := by
    have hanswers :
        ((List.range (pottsWordGeometricNodes input).length).map
          (fun k => (input, k))).map
            planarPottsGeometricTemperatureValue =
          List.ofFn (fun k : Fin (pottsWordGeometricNodes input).length =>
            ∑ i : Fin (pottsWordGeometricNodes input).length,
              pottsWordGeometricCoefficients input i *
                ((pottsWordGeometricNodes input).get i) ^ k.val) := by
      apply List.ext_getElem
      · simp
      · intro index hfirst hsecond
        have hindex : index < (pottsWordGeometricNodes input).length := by
          simpa using hfirst
        simpa using pottsWordGeometricMoment_onNodeList
          input index
    change pottsWordCoefficientPost
      (Potts.rationalPottsPresentation.lagrangeRecoveryVectorProgram.run
        (pottsWordGeometricNodes input,
          ((List.range (pottsWordGeometricNodes input).length).map
            (fun k => (input, k))).map
              planarPottsGeometricTemperatureValue)) =
        planarThreeColouringCount input
    have hreplace := congrArg
      (fun answers : List ℚ =>
        pottsWordCoefficientPost
          (Potts.rationalPottsPresentation.lagrangeRecoveryVectorProgram.run
            (pottsWordGeometricNodes input, answers))) hanswers
    calc
      _ = pottsWordCoefficientPost
          (Potts.rationalPottsPresentation.lagrangeRecoveryVectorProgram.run
            (pottsWordGeometricNodes input,
              List.ofFn (fun k : Fin (pottsWordGeometricNodes input).length =>
                ∑ i : Fin (pottsWordGeometricNodes input).length,
                  pottsWordGeometricCoefficients input i *
                    ((pottsWordGeometricNodes input).get i) ^ k.val))) :=
            hreplace
      _ = _ := by
        have hrecover :=
          Presentation.lagrangeRecoveryVector_exactMoments
          Potts.rationalPottsPresentation
          (pottsWordGeometricNodes input)
          (pottsWordGeometricNodes_nodup input)
          (pottsWordGeometricCoefficients input)
        exact (congrArg pottsWordCoefficientPost hrecover).trans
          (pottsWordCoefficientPost_ofFn input)

end Undec.Core.Holant.Problem
