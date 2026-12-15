module

public import Undec.Core.Holant.Problem.TutteDiagonalColourTermArithmetic
public import Undec.Core.Holant.Problem.PlanarPottsColourPowerMarkers
public import Undec.Core.Holant.Complexity.Structured.IntegerArithmetic
public import Mathlib.Tactic

/-!
# Source-paid value of one chromatic recovery term

A term multiplies one signed shifted-digit coefficient by the
original-size parity sign and a power of three. The source rotation
table supplies the physical marker frames for that power. The
program is total on arbitrary framed inputs; exactness at a certified
plane-map source follows from its vertex-count bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Potts

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "NL" => listBitEncoding N
local notation "Tables" => prodBitEncoding NL NL
local notation "NN" => prodBitEncoding N N
local notation "NNNN" => prodBitEncoding NN NN
local notation "Index" => prodBitEncoding NNNN N
local notation "Packet" => prodBitEncoding Tables Index
local notation "Input" => prodBitEncoding Packet I

/-- Complete standard-TM2 term client. Its input carries the source
numeric tables, `(((m,h),(R,e)),V)`, and the signed coefficient. -/
noncomputable def diagonalColourTermProgram :
    Program
      (((List ℕ × List ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) × ℤ)
      ℤ Input I := by
  let packet : Program _ _ Input Packet :=
    projectFirst Packet I
  let coefficient : Program _ ℤ Input I :=
    projectSecond Packet I
  let tables : Program _ (List ℕ × List ℕ) Input Tables :=
    (projectFirst Tables Index).comp packet
  let index : Program _ (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) Input Index :=
    (projectSecond Tables Index).comp packet
  let pairs : Program _ ((ℕ × ℕ) × (ℕ × ℕ)) Input NNNN :=
    (projectFirst NNNN N).comp index
  let sizeAndDigit : Program _ (ℕ × ℕ) Input NN :=
    (projectFirst NN NN).comp pairs
  let sign : Program _ ℤ Input I :=
    diagonalColourSignProgram.comp sizeAndDigit
  let exponent : Program _ ℕ Input N :=
    diagonalColourExponentProgram.comp index
  let power : Program _ ℕ Input N :=
    planarPottsThreePowerFromTablesProgram.comp
      (tables.fanout exponent)
  let signedPower : Program _ ℤ Input I :=
    naturalToInteger.comp power
  let signedCoefficient :=
    integerMultiplication.comp (coefficient.fanout sign)
  exact integerMultiplication.comp
    (signedCoefficient.fanout signedPower)

@[simp] theorem diagonalColourTermProgram_run
    (tables : List ℕ × List ℕ)
    (m V R h exponent : ℕ) (coefficient : ℤ) :
    diagonalColourTermProgram.run
      ((tables, (((m, h), (R, exponent)), V)), coefficient) =
        coefficient * (-1 : ℤ) ^ (m - h) *
          (3 ^ min (diagonalColourExponent m V R h exponent)
            tables.1.length : ℕ) := by
  rcases tables with ⟨rotation, pairing⟩
  simp [diagonalColourTermProgram]

/-- At a certified public source the exponent is at most its vertex
count, hence at most the number of actual rotation frames. The
bounded-power client therefore computes the exact chromatic term. -/
theorem diagonalColourTermProgram_source
    (input : PlanarPottsInput)
    (m R h exponent : ℕ) (coefficient : ℤ) :
    let V := planarPottsCanonicalVertexCount input
    diagonalColourTermProgram.run
      ((numericPottsTables input, (((m, h), (R, exponent)), V)),
        coefficient) =
      coefficient * (-1 : ℤ) ^ (m - h) *
        (3 : ℤ) ^ diagonalColourExponent m V R h exponent := by
  let V := planarPottsCanonicalVertexCount input
  have hbound := diagonalColourExponent_le_vertexCount
    m V R h exponent
  have hmarker := planarPottsThreePowerFromTablesProgram_source
    input (diagonalColourExponent m V R h exponent) hbound
  have hrotation := numericPottsTables_rotation_length input
  have hvertices := planarPottsCanonicalVertexCount_le_dartCount input
  change diagonalColourTermProgram.run
    ((numericPottsTables input, (((m, h), (R, exponent)), V)),
      coefficient) = _
  rw [diagonalColourTermProgram_run]
  have hlength :
      min (diagonalColourExponent m V R h exponent)
        (numericPottsTables input).1.length =
      diagonalColourExponent m V R h exponent := by
    rw [hrotation]
    exact min_eq_left (hbound.trans hvertices)
  rw [hlength]
  norm_cast

end Undec.Core.Holant.Problem
