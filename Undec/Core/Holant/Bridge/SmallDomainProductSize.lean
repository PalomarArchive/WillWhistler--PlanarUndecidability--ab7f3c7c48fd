module

public import Undec.Core.Holant.Bridge.SmallDomainSemantics
public import Undec.Core.Holant.Bridge.ChallengeArithmeticEncoding
public import Mathlib.Tactic

/-!
# Bit growth of products from a fixed palette

Every factor selected by a small-domain row comes from one finite palette.
The common coordinate denominator and numerator bounds therefore grow as
fixed-base powers of the number of factors. Their binary encodings grow only
linearly. The bound applies to every prefix product used by a future fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- Every coordinate of a product of fixed-palette weights has height at
most one fixed-base power in the number of factors. -/
theorem fixedPaletteProduct_coordinateHeight_le
    {d : ℕ} (P : Presentation d)
    (weights : List P.K)
    (hweights : ∀ weight ∈ weights,
      weight ∈ P.fieldPaletteValues)
    (i : Fin P.dimension) :
    ratHeight (P.coordinates weights.prod i) ≤
      P.heightBase ^ (weights.length + 1) := by
  let values := P.heightValues P.fieldPaletteValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := P.heightBase
  have hbound :=
    P.coordinateBound_listProd P.fieldPaletteValues
      weights hweights
  obtain ⟨numerator, hcoordinate, hnum⟩ :=
    hbound.coordinates i
  have hB : B ≤ C := P.heightBase_numerator_le
  have hstep : P.dimension * B ≤ C :=
    P.heightBase_step_le
  have hD : D ≤ C := P.heightBase_denominator_le
  have hnumerator :
      B * (P.dimension * B) ^ weights.length ≤
        C ^ (weights.length + 1) := by
    calc
      B * (P.dimension * B) ^ weights.length ≤
          C * C ^ weights.length :=
        Nat.mul_le_mul hB
          (Nat.pow_le_pow_left hstep _)
      _ = C ^ (weights.length + 1) := by
        rw [pow_succ]
        ring
  have hdenominator :
      D ^ (weights.length + 1) ≤
        C ^ (weights.length + 1) :=
    Nat.pow_le_pow_left hD _
  rw [hcoordinate]
  exact (ratHeight_divInt_le numerator
    (D ^ (weights.length + 1)) hbound.denominator_pos).trans
      (max_le (hnum.trans hnumerator)
        hdenominator)

/-- The canonical exact coordinate bit word of each fixed-palette product
has length linear in the number of factors. -/
theorem fixedPaletteProduct_bitSize_le
    {d : ℕ} (P : Presentation d)
    (weights : List P.K)
    (hweights : ∀ weight ∈ weights,
      weight ∈ P.fieldPaletteValues) :
    P.bitEncoding.size weights.prod ≤
      4 * (2 + P.dimension *
        (5 + 2 * ((weights.length + 1) *
          Nat.size P.heightBase + 1))) := by
  have hheight : ∀ i : Fin P.dimension,
      ratHeight (P.coordinates weights.prod i) ≤
        P.heightBase ^ (weights.length + 1) :=
    fixedPaletteProduct_coordinateHeight_le P weights hweights
  have hword := P.encodeValue_length_le_of_coordinateHeight
    weights.prod (P.heightBase ^ (weights.length + 1))
    hheight
  have hpower := natSize_pow_le P.heightBase
    (weights.length + 1)
  have hbits :=
    coordinateRatBitEncoding_size_le_four_encodeValue_length
      P weights.prod
  rw [coordinateRatBitEncoding_eq_bitEncoding] at hbits
  calc
    P.bitEncoding.size weights.prod ≤
        4 * (encodeValue P weights.prod).length := hbits
    _ ≤ 4 * (2 + P.dimension *
        (5 + 2 * Nat.size
          (P.heightBase ^ (weights.length + 1)))) :=
      Nat.mul_le_mul_left 4 hword
    _ ≤ 4 * (2 + P.dimension *
        (5 + 2 * ((weights.length + 1) *
          Nat.size P.heightBase + 1))) := by
      gcongr

/-- Every prefix product has the same linear bound in the full list length.
This is the intermediate-state estimate needed by a fixed-initial-state
fold over palette weights. -/
theorem fixedPalettePrefixProduct_bitSize_le
    {d : ℕ} (P : Presentation d)
    (weights : List P.K)
    (hweights : ∀ weight ∈ weights,
      weight ∈ P.fieldPaletteValues)
    (count : ℕ) :
    P.bitEncoding.size (weights.take count).prod ≤
      4 * (2 + P.dimension *
        (5 + 2 * ((weights.length + 1) *
          Nat.size P.heightBase + 1))) := by
  have hprefix : ∀ weight ∈ weights.take count,
      weight ∈ P.fieldPaletteValues := by
    intro weight hweight
    exact hweights weight (List.mem_of_mem_take hweight)
  have hsize := fixedPaletteProduct_bitSize_le
    P (weights.take count) hprefix
  have hlength : (weights.take count).length ≤
      weights.length := by simp
  calc
    P.bitEncoding.size (weights.take count).prod ≤
      4 * (2 + P.dimension *
        (5 + 2 * (((weights.take count).length + 1) *
          Nat.size P.heightBase + 1))) := hsize
    _ ≤ 4 * (2 + P.dimension *
        (5 + 2 * ((weights.length + 1) *
          Nat.size P.heightBase + 1))) := by
      gcongr

end Undec.Core.Holant.Bridge
