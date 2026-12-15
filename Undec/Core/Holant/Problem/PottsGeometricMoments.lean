module

public import Undec.Core.Holant.Problem.PlanarPottsPolynomial

/-!
# Geometric Potts temperatures as power moments

The existing Potts interpolation queries at consecutive temperatures
`t = k`; those are polynomial evaluations and do not satisfy the
power-moment interface. Sampling instead at `t = 2^k` gives moments
whose distinct nodes are `2^i` and whose coefficients are exactly the
spin-polynomial coefficients. The input's represented-edge count fixes
the list length. This is a semantic identity; a palette realization of
each geometric-temperature query is a separate resource.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

/-- The `i`th node is the rational integer `2^i`. -/
def pottsGeometricNode (input : PlanarPottsInput)
    (i : Fin (planarPottsSampleCount input)) : ℚ :=
  (2 : ℚ) ^ i.val

/-- The spin-polynomial coefficient at the same index. -/
noncomputable def pottsGeometricCoefficient
    (input : PlanarPottsInput)
    (i : Fin (planarPottsSampleCount input)) : ℚ :=
  ((planarPottsPolynomial input).coeff i.val : ℤ)

/-- One physical node for every potential polynomial coefficient. -/
def pottsGeometricNodes (input : PlanarPottsInput) : List ℚ :=
  List.ofFn (pottsGeometricNode input)

theorem pottsGeometricNodes_length (input : PlanarPottsInput) :
    (pottsGeometricNodes input).length =
      planarPottsSampleCount input := by
  simp [pottsGeometricNodes]

/-- The geometric nodes are distinct in characteristic zero. -/
theorem pottsGeometricNodes_nodup (input : PlanarPottsInput) :
    (pottsGeometricNodes input).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  exact Fin.ext ((pow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) hij)

/-- A geometric-temperature Potts query is exactly the indexed power
moment required by the fixed-field Lagrange recovery vector. -/
theorem planarPottsTemperatureValue_geometricMoment
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsTemperatureValue (input, (2 : ℚ) ^ k) =
      ∑ i : Fin (planarPottsSampleCount input),
        pottsGeometricCoefficient input i *
          (pottsGeometricNode input i) ^ k := by
  rw [planarPottsTemperatureValue_eq_coefficients]
  simp only [pottsGeometricCoefficient, pottsGeometricNode]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← pow_mul, ← pow_mul]
  congr 1
  exact Nat.mul_comm _ _

/-- The recovered coefficients evaluate at `-1` to the named planar
three-colouring count. -/
theorem pottsGeometricCoefficients_eval_neg_one
    (input : PlanarPottsInput) :
    ∑ i : Fin (planarPottsSampleCount input),
      pottsGeometricCoefficient input i * (-1 : ℚ) ^ i.val =
        (planarThreeColouringCount input : ℚ) := by
  rw [← planarPottsTemperatureValue_neg_one]
  rw [planarPottsTemperatureValue_eq_coefficients]
  rfl

/-- The same moment equation holds for any sample count beyond the
certified degree. This includes the schedule paid for by the complete
public map word. -/
theorem planarPottsTemperatureValue_geometricMoment_atCount
    (input : PlanarPottsInput) (sampleCount : ℕ)
    (hcount :
      (planarPottsEdgeRepresentatives input.val).card < sampleCount)
    (k : ℕ) :
    planarPottsTemperatureValue (input, (2 : ℚ) ^ k) =
      ∑ i : Fin sampleCount,
        ((planarPottsPolynomial input).coeff i.val : ℤ) *
          ((2 : ℚ) ^ i.val) ^ k := by
  have hdegree :=
    (planarPottsPolynomial_natDegree_le input).trans_lt hcount
  unfold planarPottsTemperatureValue
  rw [Polynomial.eval₂_eq_sum_range'
    (Int.castRingHom ℚ) hdegree ((2 : ℚ) ^ k)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The public-word schedule and its geometric node list. -/
def pottsWordGeometricNodes (input : PlanarPottsInput) : List ℚ :=
  List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
    (2 : ℚ) ^ i.val)

theorem pottsWordGeometricNodes_nodup (input : PlanarPottsInput) :
    (pottsWordGeometricNodes input).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  exact Fin.ext ((pow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) hij)

/-- The exact power moments for the already compiled public query
schedule. -/
theorem planarPottsWord_geometricMoment
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsTemperatureValue (input, (2 : ℚ) ^ k) =
      ∑ i : Fin (planarPottsWordSampleCount input),
        ((planarPottsPolynomial input).coeff i.val : ℤ) *
          ((2 : ℚ) ^ i.val) ^ k :=
  planarPottsTemperatureValue_geometricMoment_atCount input
    (planarPottsWordSampleCount input)
    (planarPottsEdgeCount_lt_wordSampleCount input) k

/-- The corresponding recovered coefficient vector still evaluates to
the proper-colouring count at `-1`. -/
theorem planarPottsWord_coefficients_eval_neg_one
    (input : PlanarPottsInput) :
    ∑ i : Fin (planarPottsWordSampleCount input),
      ((planarPottsPolynomial input).coeff i.val : ℤ) *
        (-1 : ℚ) ^ i.val =
          (planarThreeColouringCount input : ℚ) := by
  rw [← planarPottsTemperatureValue_neg_one]
  unfold planarPottsTemperatureValue
  have hdegree :=
    (planarPottsPolynomial_natDegree_le input).trans_lt
      (planarPottsEdgeCount_lt_wordSampleCount input)
  rw [Polynomial.eval₂_eq_sum_range'
    (Int.castRingHom ℚ) hdegree (-1)]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => ((planarPottsPolynomial input).coeff i : ℤ) *
      (-1 : ℚ) ^ i) _)

end Undec.Core.Holant.Problem
