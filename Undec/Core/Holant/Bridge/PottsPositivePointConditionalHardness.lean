module

public import Undec.Core.Holant.Bridge.PottsQColouringSourceHardness
public import Mathlib.Tactic

/-!
# Conditional hardness of the fixed positive Potts point

At edge weight one, the parallel interpolation nodes are powers of
two. This module discharges their nonzero and infinite-order conditions
over every exact number-field presentation. The named planar
`q`-colouring completeness premise remains explicit.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- Two has infinite multiplicative order in every supplied exact
coefficient field of characteristic zero. -/
theorem positivePottsTwo_not_finite
    {q : ℕ} (P : Presentation q) :
    ¬ IsOfFinOrder (2 : P.K) := by
  intro hfinite
  rcases (isOfFinOrder_iff_pow_eq_one).mp hfinite with
    ⟨n, hn, hpow⟩
  have hpowQ : (2 : ℚ) ^ n = 1 := by
    apply (algebraMap ℚ P.K).injective
    simpa using hpow
  have hfiniteQ : IsOfFinOrder (2 : ℚ) :=
    (isOfFinOrder_iff_pow_eq_one).mpr ⟨n, hn, hpowQ⟩
  have hnorm := hfiniteQ.norm_eq_one
  have hnormReal : |(2 : ℝ)| = 1 := by
    simpa only [Real.norm_eq_abs, Rat.cast_ofNat] using
      (Rat.norm_cast_real (2 : ℚ)).trans hnorm
  norm_num at hnormReal

/-- The actual four-signature `I_q+J_q` palette is sharp-counting hard
once the named planar `q`-colouring source theorem is supplied. -/
theorem qFixedPositivePotts_isSharpPHard_of_qColouringSource
    {q : ℕ} (P : Presentation q)
    (hpalette : P.palette = Potts.qFixedPalette q (1 : P.K))
    (hsource : PlanarQColouringsSharpPComplete q) :
    IsSharpPHard P := by
  apply qFixedPotts_isSharpPHard_of_qColouringSource
    P 1 hpalette
  · have htwo : (2 : ℚ) ≠ 0 := by norm_num
    have htwoK : (2 : P.K) ≠ 0 := by
      simpa using (algebraMap ℚ P.K).injective.ne htwo
    have hsum : (1 : P.K) + 1 = 2 := by ring
    rw [hsum]
    exact htwoK
  · simpa only [one_add_one_eq_two] using
      positivePottsTwo_not_finite P
  · exact hsource

end Undec.Core.Holant.Bridge
