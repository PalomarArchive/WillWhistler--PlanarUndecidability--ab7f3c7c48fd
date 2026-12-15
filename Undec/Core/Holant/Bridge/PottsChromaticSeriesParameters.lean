module

public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarExpansionAlgebra
public import Mathlib.Analysis.Normed.Ring.Finite

/-!
# The generic series branch at the chromatic point

For a fixed integer `q ≥ 4`, the chromatic Potts weight is `v = -1`.
Its first Tutte coordinate `1-q` is nonzero and has infinite
multiplicative order in every supplied exact field presentation.
Consequently the existing generic series-factor and node theorems
apply without an extra non-torsion premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

private theorem chromatic_first_coordinate
    {q : ℕ} (P : Presentation q) :
    1 + (q : P.K) / (-1 : P.K) =
      (algebraMap ℚ P.K) (1 - (q : ℚ)) := by
  simp only [map_sub, map_one, map_natCast]
  ring

theorem chromatic_first_coordinate_ne_zero
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q) :
    1 + (q : P.K) / (-1 : P.K) ≠ 0 := by
  rw [chromatic_first_coordinate P]
  have hq1 : (q : ℚ) ≠ 1 := by
    exact_mod_cast (show q ≠ 1 by omega)
  have hr : 1 - (q : ℚ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  simpa using (algebraMap ℚ P.K).injective.ne hr

theorem chromatic_first_coordinate_not_finite
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q) :
    ¬ IsOfFinOrder (1 + (q : P.K) / (-1 : P.K)) := by
  rw [chromatic_first_coordinate P]
  intro hfinite
  rcases (isOfFinOrder_iff_pow_eq_one).mp hfinite with ⟨n, hn, hpow⟩
  have hpowQ : (1 - (q : ℚ)) ^ n = 1 := by
    apply (algebraMap ℚ P.K).injective
    simpa using hpow
  have hfiniteQ : IsOfFinOrder (1 - (q : ℚ)) :=
    (isOfFinOrder_iff_pow_eq_one).mpr ⟨n, hn, hpowQ⟩
  have hnorm := hfiniteQ.norm_eq_one
  have hnorm' : |(1 - (q : ℝ))| = 1 := by
    simpa only [Real.norm_eq_abs, Rat.cast_sub, Rat.cast_one,
      Rat.cast_natCast] using
      (Rat.norm_cast_real (1 - (q : ℚ))).trans hnorm
  have hlt : (1 : ℝ) - q < -1 := by
    exact_mod_cast (show (1 : ℤ) - (q : ℤ) < -1 by omega)
  rw [abs_of_neg (by linarith : (1 : ℝ) - q < 0)] at hnorm'
  linarith

theorem chromatic_series_factor_ne_zero
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q) (r : ℕ) :
    pottsScalarSeriesFactor (q : P.K) (-1) (r + 1) ≠ 0 := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  apply pottsScalarSeriesFactor_ne_zero_of_not_finite
    (q : P.K) (-1) r
  · exact_mod_cast (show q ≠ 0 by omega)
  · norm_num
  · exact chromatic_first_coordinate_not_finite hq P

theorem chromatic_series_nodes_injective
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q) :
    Function.Injective
      (fun r : ℕ => pottsScalarSeriesWeight (q : P.K) (-1) (r + 1)) := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  apply pottsScalarSeriesNodes_injective (q : P.K) (-1)
  · exact_mod_cast (show q ≠ 0 by omega)
  · norm_num
  · exact chromatic_first_coordinate_ne_zero hq P
  · exact chromatic_first_coordinate_not_finite hq P

end Undec.Core.Holant.Bridge
