module

public import Undec.Core.Holant.Bridge.SmallDomainProductSize

/-!
# Bit size of products from any fixed finite field vocabulary

The coordinate-height infrastructure is independent of palette semantics.
A finite set of exact field constants supplies one height base; products
of arbitrarily many members then have coordinate words linear in the
number of factors.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- One base dominating the common denominator, numerator, and
multiplication-step numerator bounds for a finite field vocabulary. -/
noncomputable def finiteProductHeightBase
    {d : ℕ} (P : Presentation d) (weights : Finset P.K) : ℕ :=
  let values := P.heightValues weights
  max (commonDenominator values)
    (max (commonNumeratorBound values)
      (P.dimension * commonNumeratorBound values))

/-- Every coordinate of a product over one finite field vocabulary has
height at most a fixed-base power of the number of factors. -/
theorem finiteProduct_coordinateHeight_le
    {d : ℕ} (P : Presentation d)
    (weights : Finset P.K)
    (factors : List P.K)
    (hmem : ∀ factor ∈ factors, factor ∈ weights)
    (coord : Fin P.dimension) :
    ratHeight (P.coordinates factors.prod coord) ≤
      (finiteProductHeightBase P weights) ^ (factors.length + 1) := by
  let values := P.heightValues weights
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := finiteProductHeightBase P weights
  have hbound := P.coordinateBound_listProd weights factors hmem
  obtain ⟨numerator, hcoordinate, hnum⟩ :=
    hbound.coordinates coord
  have hD : D ≤ C := by
    exact Nat.le_max_left _ _
  have hB : B ≤ C := by
    exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hstep : P.dimension * B ≤ C := by
    exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hnumerator :
      B * (P.dimension * B) ^ factors.length ≤
        C ^ (factors.length + 1) := by
    calc
      _ ≤ C * C ^ factors.length :=
        Nat.mul_le_mul hB (Nat.pow_le_pow_left hstep _)
      _ = C ^ (factors.length + 1) := by
        rw [pow_succ]
        ring
  have hdenominator :
      D ^ (factors.length + 1) ≤
        C ^ (factors.length + 1) :=
    Nat.pow_le_pow_left hD _
  rw [hcoordinate]
  exact (ratHeight_divInt_le numerator
    (D ^ (factors.length + 1)) hbound.denominator_pos).trans
      (max_le (hnum.trans hnumerator) hdenominator)

/-- In a fixed number-field presentation, coordinate bit size is linear
in the number of factors from any fixed finite vocabulary. -/
theorem finiteProduct_bitSize_le
    {d : ℕ} (P : Presentation d)
    (weights : Finset P.K)
    (factors : List P.K)
    (hmem : ∀ factor ∈ factors, factor ∈ weights) :
    P.bitEncoding.size factors.prod ≤
      4 * (2 + P.dimension *
        (5 + 2 * ((factors.length + 1) *
          Nat.size (finiteProductHeightBase P weights) + 1))) := by
  let C := finiteProductHeightBase P weights
  have hheight : ∀ coord : Fin P.dimension,
      ratHeight (P.coordinates factors.prod coord) ≤
        C ^ (factors.length + 1) :=
    finiteProduct_coordinateHeight_le P weights factors hmem
  have hword := P.encodeValue_length_le_of_coordinateHeight
    factors.prod (C ^ (factors.length + 1)) hheight
  have hpower := natSize_pow_le C (factors.length + 1)
  have hbits :=
    coordinateRatBitEncoding_size_le_four_encodeValue_length
      P factors.prod
  rw [coordinateRatBitEncoding_eq_bitEncoding] at hbits
  calc
    P.bitEncoding.size factors.prod ≤
        4 * (encodeValue P factors.prod).length := hbits
    _ ≤ 4 * (2 + P.dimension *
        (5 + 2 * Nat.size (C ^ (factors.length + 1)))) :=
      Nat.mul_le_mul_left 4 hword
    _ ≤ 4 * (2 + P.dimension *
        (5 + 2 * ((factors.length + 1) * Nat.size C + 1))) := by
      gcongr

end Undec.Core.Holant.Bridge
