module

public import Undec.Core.Holant.Bridge.PottsDirectRecovery
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionSize
public import Mathlib.Tactic

/-!
# Public answer size for the direct Potts expansion

The single rational Holant answer equals a three-colouring count. Its public
word is linear in the source dart count, so the one-answer transcript has an
explicit polynomial bound in the public map word.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- The rational presentation has one coordinate, giving a fixed eight-symbol
overhead compared with the ordinary natural word. -/
theorem pottsDirect_encodeValue_natCast_length (n : ℕ) :
    (encodeValue Potts.rationalPottsPresentation (n : ℚ)).length =
      (encodeNat n).length + 8 := by
  change (encodeList encodeRat [(n : ℚ)]).length =
    (encodeNat n).length + 8
  simp [encodeList_length, encodeRat_natCast_length]
  omega

/-- The only oracle answer has linear public length in the source word. -/
theorem pottsDirect_response_length_le_source
    (input : PlanarPottsInput) :
    (encodeList (encodeValue Potts.rationalPottsPresentation)
      [(planarThreeColouringCount input : ℚ)]).length ≤
      2 * (encodePlanarPottsInput input).length + 12 := by
  change (encodeList (fun q : ℚ => encodeList encodeRat [q])
      [(planarThreeColouringCount input : ℚ)]).length ≤
    2 * (encodePlanarPottsInput input).length + 12
  simp [encodeList_length, encodeRat_natCast_length]
  have hcount :=
    encodeNat_planarThreeColouringCount_length_le input
  have hsource :=
    dartCount_le_encodePlanarPottsInput_length input
  omega

/-- The response-length field required by `EncodedFiniteQuery`. -/
theorem pottsDirect_response_polynomialBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList (encodeValue Potts.rationalPottsPresentation)
        [(planarThreeColouringCount input : ℚ)]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 12, ?_⟩
  intro input
  simpa using pottsDirect_response_length_le_source input

end Undec.Core.Holant.Bridge
