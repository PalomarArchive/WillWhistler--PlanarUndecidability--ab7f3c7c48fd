module

public import Undec.Core.Holant.Bridge.PottsE5PositiveRationalComplete
public import Undec.Core.Holant.Bridge.PottsFixedPointHardness
public import Undec.Core.Holant.Bridge.PottsPositivePointConditionalHardness
public import Undec.Core.Holant.Bridge.PottsThickeningPublicEncoding

/-!
# Public completeness of the fixed positive Potts point

The unconditional E5 planar-colouring source composes with the
already costed weight-one parallel interpolation. This supplies the
exact fixed-point premise consumed by `PottsFixedPointHardness` in
every exact q-state presentation, without a palette-gadget assumption.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

private theorem noComma_encodeBits_positivePoint
    (input : List Bool) (symbol : Alphabet)
    (hsymbol : symbol ∈ encodeBits input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
  cases bit <;> decide

/-- For each q ≥ 4 and any exact coefficient presentation, the
weight-one planar Potts value is a public-word sharp-counting complete
point source. -/
theorem planarPositivePottsPointSharpPComplete
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q) :
    PlanarPottsPointSharpPComplete P (1 : P.K) := by
  intro problem
  obtain ⟨initial⟩ := planarQColouringsSharpPComplete q hq problem
  have hnonzero : (1 : P.K) + 1 ≠ 0 := by
    have htwo : (2 : ℚ) ≠ 0 := by norm_num
    have htwoK : (2 : P.K) ≠ 0 := by
      simpa using (algebraMap ℚ P.K).injective.ne htwo
    simpa only [one_add_one_eq_two] using htwoK
  have hnotFinite : ¬ IsOfFinOrder ((1 : P.K) + 1) := by
    simpa only [one_add_one_eq_two] using
      positivePottsTwo_not_finite P
  exact ⟨EncodedFiniteQuery.comp initial
    (pottsThickeningEncodedFiniteQuery P q (1 : P.K)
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
    noComma_encodeBits_positivePoint⟩

end Undec.Core.Holant.Bridge
