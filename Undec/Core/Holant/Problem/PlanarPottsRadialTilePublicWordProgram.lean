module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRotationEntryProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialPairingEntryProgram
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Source-paid public word for one arithmetic radial tile

The unary width pays for the two complete numeric table rows. A framed
list length computes the dart count, a framed append joins the rows,
and the Potts fields serializer prints the exact statement word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "U" => unaryNatBitEncoding

/-- The physical count and concatenated table fields of one radial tile. -/
noncomputable def radialTilePublicFieldsProgram :
    Program ℕ (ℕ × List ℕ) U (prodBitEncoding N NL) := by
  let rotation := radialRotationRowProgram
  let pairing := radialPairingRowProgram
  let count := (lengthFramedList N).comp rotation
  let table := (appendFramedList N).comp
    (rotation.fanout pairing)
  exact count.fanout table

/-- The fields machine is total, including at width zero. -/
@[simp] theorem radialTilePublicFieldsProgram_run (k : ℕ) :
    radialTilePublicFieldsProgram.run k =
      (12 * k * k + 4 * k,
        (List.range (12 * k * k + 4 * k)).map
            (radialRotationEntryNumber k) ++
          (List.range (12 * k * k + 4 * k)).map
            (radialPairingEntryNumber k)) := by
  simp [radialTilePublicFieldsProgram,
    radialRotationRowProgram_run,
    radialPairingRowProgram_run]

/-- At positive width, these are precisely the certified tile's
public numeric fields. -/
theorem radialTilePublicFieldsProgram_correct
    (k : ℕ) (hk : 0 < k) :
    radialTilePublicFieldsProgram.run k =
      Potts.numericPottsPublicFields
        (radialTileArithmeticInput k hk) := by
  rw [radialTileArithmeticInput_publicFields]
  simp [radialTilePublicFieldsProgram,
    radialRotationRowProgram_table k hk,
    radialPairingRowProgram_table k hk,
    (radialTileArithmeticTables_lengths k hk).1,
    radialTileDartCount_eq k hk]
  cases radialTileArithmeticTables k hk with
  | mk first second => simp

/-- Standard TM2 writer for the complete official planar Potts input
word of one radial tile. -/
noncomputable def radialTilePublicWordProgram :
    Program ℕ (List Undec.Core.Holant.Statement.Alphabet)
      U Undec.Core.Holant.Bridge.alphabetWordBitEncoding :=
  Potts.publicFieldsWord.comp radialTilePublicFieldsProgram

/-- The machine's total value is the public pair word for its printed
count and numeric table, at every natural width. -/
theorem radialTilePublicWordProgram_run (k : ℕ) :
    radialTilePublicWordProgram.run k =
      Undec.Core.Holant.Statement.encodePair
        Undec.Core.Holant.Statement.encodeNat
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat)
        (radialTilePublicFieldsProgram.run k) := by
  simp [radialTilePublicWordProgram]

/-- Width zero has a defined empty-table word. -/
theorem radialTilePublicWordProgram_zero :
    radialTilePublicWordProgram.run 0 =
      Undec.Core.Holant.Statement.encodePair
        Undec.Core.Holant.Statement.encodeNat
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat) (0, []) := by
  rw [radialTilePublicWordProgram_run,
    radialTilePublicFieldsProgram_run]
  simp

/-- At positive width the printed symbols are the official source word
of the certified planar radial tile. -/
theorem radialTilePublicWordProgram_correct
    (k : ℕ) (hk : 0 < k) :
    radialTilePublicWordProgram.run k =
      encodePlanarPottsInput (radialTileArithmeticInput k hk) := by
  rw [radialTilePublicWordProgram_run,
    radialTilePublicFieldsProgram_correct k hk]
  exact (Potts.encodePlanarPottsInput_eq_fields
    (radialTileArithmeticInput k hk)).symm

/-- The value in the explicit count-and-table form of the certified
tile's official word theorem. -/
theorem radialTilePublicWordProgram_publicWord
    (k : ℕ) (hk : 0 < k) :
    radialTilePublicWordProgram.run k =
      Undec.Core.Holant.Statement.encodePair
        Undec.Core.Holant.Statement.encodeNat
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat)
        (RadialTileDartCount k,
          (radialTileArithmeticTables k hk).1 ++
            (radialTileArithmeticTables k hk).2) := by
  rw [radialTilePublicWordProgram_correct k hk,
    radialTileArithmeticInput_publicWord]

/-- The composed writer carries a standard TM2 polynomial-time
certificate for its public-word output encoding. -/
theorem radialTilePublicWordProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable U
      Undec.Core.Holant.Bridge.alphabetWordBitEncoding
      radialTilePublicWordProgram.run :=
  radialTilePublicWordProgram.polytime

/-- The printed word has a quartic bit bound in its unary source width. -/
theorem radialTilePublicWordProgram_sourceSize_le
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Bridge.alphabetWordBitEncoding.size
        (radialTilePublicWordProgram.run k) ≤
      1750 * ((U).size k + 1) ^ 4 := by
  rw [radialTilePublicWordProgram_correct k hk]
  rw [Undec.Core.Holant.Bridge.alphabetWordBitEncoding_size]
  let n := RadialTileDartCount k
  have hword :
      (encodePlanarPottsInput
        (radialTileArithmeticInput k hk)).length ≤
        2 * (n + 1) ^ 2 + 4 := by
    have h := encodePlanarPottsInput_length_le_dartCount
      (radialTileArithmeticInput k hk)
    change (encodePlanarPottsInput
      (radialTileArithmeticInput k hk)).length ≤
        2 * (n + 1) ^ 2 + 4 at h
    exact h
  have hnp : n + 1 ≤ 17 * (k + 1) ^ 2 := by
    dsimp [n]
    rw [radialTileDartCount_eq k hk]
    nlinarith
  have hsq : (n + 1) ^ 2 ≤ 289 * (k + 1) ^ 4 := by
    calc
      (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
      _ ≤ (17 * (k + 1) ^ 2) * (17 * (k + 1) ^ 2) :=
        Nat.mul_le_mul hnp hnp
      _ = 289 * (k + 1) ^ 4 := by ring
  have hpow : 1 ≤ (k + 1) ^ 4 := by nlinarith
  have hsource : k + 1 ≤ (U).size k + 1 := by
    have h := value_le_unaryNatBitEncoding_size k
    omega
  have hsourcePower :
      (k + 1) ^ 4 ≤ ((U).size k + 1) ^ 4 :=
    Nat.pow_le_pow_left hsource 4
  calc
    3 * (encodePlanarPottsInput
        (radialTileArithmeticInput k hk)).length ≤
        3 * (2 * (n + 1) ^ 2 + 4) :=
      Nat.mul_le_mul_left 3 hword
    _ ≤ 1750 * (k + 1) ^ 4 := by omega
    _ ≤ 1750 * ((U).size k + 1) ^ 4 :=
      Nat.mul_le_mul_left 1750 hsourcePower

end Undec.Core.Holant.Problem
