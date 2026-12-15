module

public import Undec.Core.Holant.Bridge.PottsE5PositivePointComplete
public import Undec.Core.Holant.Bridge.PottsFixedPointHardness
public import Undec.Core.Holant.Bridge.PottsThickeningPublicEncoding
public import Mathlib.Tactic

/-!
# Positive integer Potts points

The checked planar q-colouring source and parallel interpolation give
every fixed positive integer edge weight. This includes the diagonal
Tutte point with q = n² and edge weight n.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact

private theorem noComma_encodeBits_integerPoint
    (input : List Bool) (symbol : Alphabet)
    (hsymbol : symbol ∈ encodeBits input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
  cases bit <;> decide

/-- A natural scalar at least two is not torsion in an exact
characteristic-zero presentation. -/
theorem positivePottsNat_not_finite
    {q : ℕ} (P : Presentation q) (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsOfFinOrder (m : P.K) := by
  intro hfinite
  rcases (isOfFinOrder_iff_pow_eq_one).mp hfinite with
    ⟨n, hn, hpow⟩
  have hpowQ : (m : ℚ) ^ n = 1 := by
    apply (algebraMap ℚ P.K).injective
    simpa using hpow
  have hfiniteQ : IsOfFinOrder (m : ℚ) :=
    (isOfFinOrder_iff_pow_eq_one).mpr ⟨n, hn, hpowQ⟩
  have hnorm := hfiniteQ.norm_eq_one
  have hnormReal : |(m : ℝ)| = 1 := by
    simpa only [Real.norm_eq_abs, Rat.cast_natCast] using
      (Rat.norm_cast_real (m : ℚ)).trans hnorm
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)] at hnormReal
  linarith

/-- The fixed positive integer-weight Potts point is a costed
sharp-counting source for every q at least four. -/
theorem planarPositiveIntegerPottsPointSharpPComplete
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (m : ℕ) (hm : 0 < m) :
    PlanarPottsPointSharpPComplete P (m : P.K) := by
  intro problem
  obtain ⟨initial⟩ := planarQColouringsSharpPComplete q hq problem
  have hnonzero : (1 : P.K) + (m : P.K) ≠ 0 := by
    have hq : (1 : ℚ) + (m : ℚ) ≠ 0 := by positivity
    have hcast := (algebraMap ℚ P.K).injective.ne hq
    simpa only [map_add, map_one, map_natCast, map_zero] using hcast
  have hnotFinite : ¬ IsOfFinOrder ((1 : P.K) + (m : P.K)) := by
    simpa [Nat.cast_add, add_comm] using
      positivePottsNat_not_finite P (m + 1) (by omega)
  exact ⟨EncodedFiniteQuery.comp initial
    (pottsThickeningEncodedFiniteQuery P q (m : P.K)
      hnonzero hnotFinite)
    encodeBits_injective
    encodePlanarPottsInput_injective
    encodePlanarPottsInput_injective
    encodeNat_injective
    encodeNat_injective
    (encodeValue_injective P)
    encodeNatList_injective
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput
    wrapped_encodePlanarPottsInput
    (wrapped_encodeValue P)
    noComma_encodeBits_integerPoint⟩

/-- The actual fixed four-signature integer-weight Potts palette is
hard at every q at least four. -/
theorem qFixedPositiveIntegerPotts_isSharpPHard
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (m : ℕ) (hm : 0 < m)
    (hpalette : P.palette = qFixedPalette q (m : P.K)) :
    IsSharpPHard P :=
  qFixedPotts_isSharpPHard_of_pointAnchor P (m : P.K)
    hpalette
    (planarPositiveIntegerPottsPointSharpPComplete hq P m hm)

end Undec.Core.Holant.Bridge
