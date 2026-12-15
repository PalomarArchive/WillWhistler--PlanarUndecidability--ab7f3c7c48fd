module

public import Undec.Core.Holant.Statement.LinearFactorCoefficientHeight
public import Undec.Core.Holant.Statement.CoordinateVariableProductSize
public import Mathlib.Tactic

/-!
# Binary size of linear-factor polynomial coefficients

Every prefix coefficient of `∏ (X - C x)` has polynomial bit length in
the encoded input-node list. This bound controls the intermediate state
of a future costed polynomial-coefficient fold for arbitrary-node
Lagrange interpolation.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Both factors in the polynomial coefficient height invariant fit one
linear budget in the input node size. -/
theorem Presentation.linearFactor_sizes_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    Nat.size (P.linearFactorDenominator x) ≤
        (P.variableProductFactorCost + 1) *
          (P.bitEncoding.size x + 1) ∧
      Nat.size (P.linearFactorNumerator x) ≤
        (P.variableProductFactorCost + 1) *
          (P.bitEncoding.size x + 1) := by
  let K := P.variableProductFactorCost
  let S := P.bitEncoding.size x
  let M := P.dimension * P.dimension *
    commonNumeratorBound (P.coordinateValues x) *
    commonNumeratorBound P.structureValues
  have hfactor := P.variableProductFactor_size_le x
  change Nat.size (P.linearFactorDenominator x) +
      Nat.size M ≤ K * (S + 1) at hfactor
  have hadd := natBitEncoding_size_add_le
    (P.linearFactorDenominator x) M
  simp only [natBitEncoding_size_eq_natSize] at hadd
  change Nat.size (P.linearFactorNumerator x) ≤
    Nat.size (P.linearFactorDenominator x) + Nat.size M + 1
    at hadd
  constructor <;> nlinarith

/-- The common denominator and numerator bound for every coefficient
have binary length linear in the framed node-list size. -/
theorem Presentation.linearFactorProduct_boundSizes {d : ℕ}
    (P : Presentation d) (nodes : List P.K) :
    Nat.size
        (commonDenominator (P.coordinateValues 1) *
          (nodes.map P.linearFactorDenominator).prod) +
      Nat.size
        (commonNumeratorBound (P.coordinateValues 1) *
          (nodes.map P.linearFactorNumerator).prod) ≤
      (Nat.size (commonDenominator (P.coordinateValues 1)) +
          Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
          2 * (P.variableProductFactorCost + 1) + 2) *
        listEncodingTokenCount P.bitEncoding nodes := by
  let K := P.variableProductFactorCost + 1
  let E := P.bitEncoding
  have hD := size_map_prod_le E
    P.linearFactorDenominator K
    (fun x => (P.linearFactor_sizes_le x).1) nodes
  have hB := size_map_prod_le E
    P.linearFactorNumerator K
    (fun x => (P.linearFactor_sizes_le x).2) nodes
  have hmulD := natBitEncoding_size_mul_le
    (commonDenominator (P.coordinateValues 1))
    (nodes.map P.linearFactorDenominator).prod
  have hmulB := natBitEncoding_size_mul_le
    (commonNumeratorBound (P.coordinateValues 1))
    (nodes.map P.linearFactorNumerator).prod
  simp only [natBitEncoding_size_eq_natSize] at hmulD hmulB
  have hT : 1 ≤ listEncodingTokenCount E nodes := by
    induction nodes with
    | nil => simp [listEncodingTokenCount]
    | cons x xs ih =>
        simp only [listEncodingTokenCount]
        omega
  dsimp [K, E] at *
  nlinarith

/-- Fixed coefficient for the bit length of any intermediate
linear-factor polynomial coefficient. -/
noncomputable def Presentation.linearFactorCoefficientCost {d : ℕ}
    (P : Presentation d) : ℕ :=
  let A :=
    Nat.size (commonDenominator (P.coordinateValues 1)) +
      Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
      2 * (P.variableProductFactorCost + 1) + 2
  2 * (P.dimension * (3 * (A + 1) + 4) + 1)

/-- Every coefficient, including zero coefficients beyond the degree,
has a linear binary-size bound in the complete framed node list. -/
theorem Presentation.linearFactorProduct_coeff_size_le {d : ℕ}
    (P : Presentation d) (nodes : List P.K) (k : ℕ) :
    P.bitEncoding.size ((P.linearFactorProduct nodes).coeff k) ≤
      P.linearFactorCoefficientCost *
        listEncodingTokenCount P.bitEncoding nodes := by
  let A :=
    Nat.size (commonDenominator (P.coordinateValues 1)) +
      Nat.size (commonNumeratorBound (P.coordinateValues 1)) +
      2 * (P.variableProductFactorCost + 1) + 2
  let T := listEncodingTokenCount P.bitEncoding nodes
  let D := commonDenominator (P.coordinateValues 1) *
    (nodes.map P.linearFactorDenominator).prod
  let B := commonNumeratorBound (P.coordinateValues 1) *
    (nodes.map P.linearFactorNumerator).prod
  have hbound : Nat.size D + Nat.size B ≤ A * T :=
    P.linearFactorProduct_boundSizes nodes
  have hsize :
      P.bitEncoding.size ((P.linearFactorProduct nodes).coeff k) ≤
        2 * (P.dimension *
          (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) :=
    P.fieldSize_le_of_coordinateBound
      (P.coordinateBound_linearFactorProduct nodes k)
  have hT : 1 ≤ T := by
    dsimp [T]
    induction nodes with
    | nil => simp [listEncodingTokenCount]
    | cons x xs ih =>
        simp only [listEncodingTokenCount]
        omega
  have hlinear :
      3 * (Nat.size B + Nat.size D + 1) + 4 ≤
        (3 * (A + 1) + 4) * T := by
    nlinarith
  have hmul := Nat.mul_le_mul_left P.dimension hlinear
  calc
    P.bitEncoding.size ((P.linearFactorProduct nodes).coeff k) ≤
        2 * (P.dimension *
          (3 * (Nat.size B + Nat.size D + 1) + 4) + 1) :=
      hsize
    _ ≤ 2 * (P.dimension * ((3 * (A + 1) + 4) * T) + T) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hmul hT)
    _ = P.linearFactorCoefficientCost * T := by
      dsimp [Presentation.linearFactorCoefficientCost, A]
      ring

end Undec.Core.Holant.Statement
