module

public import Undec.Core.Holant.Problem.PlanarPottsRadialDirectPairingEntry
public import Undec.Core.Holant.Problem.PlanarPottsRadialVertexSlotPrograms
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueSlotPrograms
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.UnaryMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Mathlib.Tactic

/-!
# Physical pairing-table entry for the radial tile

The binary input is a width and a dart number. Blue darts use the
numeric vertex/slot machines and the blue successor or predecessor.
Other darts use the red and leaf entry machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "B" => boolBitEncoding
local notation "Input" => prodBitEncoding N N

/-- Standard two-tape machine for one arithmetic pairing-table entry. -/
noncomputable def radialPairingEntryProgram :
    Program (ℕ × ℕ) ℕ Input N := by
  let width : Program (ℕ × ℕ) ℕ Input N := projectFirst N N
  let dart : Program (ℕ × ℕ) ℕ Input N := projectSecond N N
  let zero : Program (ℕ × ℕ) ℕ Input N := constant Input N 0
  let one : Program (ℕ × ℕ) ℕ Input N := constant Input N 1
  let two : Program (ℕ × ℕ) ℕ Input N := constant Input N 2
  let three : Program (ℕ × ℕ) ℕ Input N := constant Input N 3
  let widthSquared := multiplication.comp (width.fanout width)
  let twoSquared := add.comp (widthSquared.fanout widthSquared)
  let fourSquared := add.comp (twoSquared.fanout twoSquared)
  let vertexMode := naturalDivMod.comp (dart.fanout three)
  let vertex := (projectFirst N N).comp vertexMode
  let mode := (projectSecond N N).comp vertexMode
  let isMain := lessThan.comp (vertex.fanout fourSquared)
  let isBlueMode := lessThan.comp (mode.fanout two)
  let both := ofFiniteDomain (prodBitEncoding B B) B
    (fun flags : Bool × Bool => flags.1 && flags.2)
  let isBlue := both.comp (isMain.fanout isBlueMode)
  let isForward := equal.comp (mode.fanout zero)
  let slot := radialVertexToSlotProgram.comp (width.fanout vertex)
  let next := radialBlueSlotNextProgram.comp (width.fanout slot)
  let prev := radialBlueSlotPrevProgram.comp (width.fanout slot)
  let target := (selectByBool N).comp
    (isForward.fanout (next.fanout prev))
  let targetVertex := radialSlotToVertexProgram.comp
    (width.fanout target)
  let base := multiplication.comp (three.fanout targetVertex)
  let offset := (selectByBool N).comp
    (isForward.fanout (one.fanout zero))
  let blue := add.comp (base.fanout offset)
  exact ((selectByBool N).comp
    (isBlue.fanout (blue.fanout radialRedLeafEntryProgram))).transport
      (fun input => radialPairingEntryNumber input.1 input.2)
      (by
        rintro ⟨k, index⟩
        simp [radialPairingEntryNumber,
          isBlue, isMain, isBlueMode, both,
          blue, base, offset, targetVertex,
          target, next, prev, slot, isForward,
          vertexMode, vertex, mode,
          fourSquared, twoSquared, widthSquared,
          width, dart, zero, one, two, three,
          show k * k + k * k + (k * k + k * k) =
            4 * k * k by ring])

@[simp] theorem radialPairingEntryProgram_run
    (k dart : ℕ) :
    radialPairingEntryProgram.run (k, dart) =
      radialPairingEntryNumber k dart := rfl

/-- The physical entry machine computes the certified full-tile pairing
at every valid dart number. -/
theorem radialPairingEntryProgram_mapCode
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    radialPairingEntryProgram.run (k, dart.val) =
      ((radialTileArithmeticMapCode k hk).pairing dart).val := by
  rw [radialPairingEntryProgram_run]
  exact radialPairingEntryNumber_mapCode k hk dart

/-- A unary input width prints the complete arithmetic radial pairing
table in public dart-number order. -/
noncomputable def radialPairingRowProgram :
    Program ℕ (List ℕ)
      unaryNatBitEncoding (listBitEncoding N) := by
  let width := Program.identity unaryNatBitEncoding
  let widthSquared := mulUnary.comp (width.fanout width)
  let twoSquared := addUnary.comp (widthSquared.fanout widthSquared)
  let fourSquared := addUnary.comp (twoSquared.fanout twoSquared)
  let eightSquared := addUnary.comp (fourSquared.fanout fourSquared)
  let twelveSquared := addUnary.comp (eightSquared.fanout fourSquared)
  let twoWidth := addUnary.comp (width.fanout width)
  let fourWidth := addUnary.comp (twoWidth.fanout twoWidth)
  let count := addUnary.comp (twelveSquared.fanout fourWidth)
  let indices := unaryRange.comp count
  let binaryWidth := unaryToBinary
  exact (retainedWordRow radialPairingEntryProgram).comp
    (binaryWidth.fanout indices)

/-- The physical pairing row contains exactly `12k²+4k` entries. -/
theorem radialPairingRowProgram_run (k : ℕ) :
    radialPairingRowProgram.run k =
      (List.range (12 * k * k + 4 * k)).map
        (radialPairingEntryNumber k) := by
  simp [radialPairingRowProgram]
  congr 1
  ring_nf

/-- At positive widths, the printed row is the official pairing table
of the certified planar arithmetic tile. -/
theorem radialPairingRowProgram_table
    (k : ℕ) (hk : 0 < k) :
    radialPairingRowProgram.run k =
      (radialTileArithmeticTables k hk).2 := by
  rw [radialPairingRowProgram_run,
    ← radialTileDartCount_eq k hk]
  change (List.range (RadialTileDartCount k)).map
      (radialPairingEntryNumber k) =
    List.ofFn (fun dart : Fin (RadialTileDartCount k) =>
      ((radialTileArithmeticMapCode k hk).pairing dart).val)
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hi : index < RadialTileDartCount k := by
      simpa using hleft
    simpa only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn, radialPairingEntryProgram_run] using
      radialPairingEntryProgram_mapCode k hk ⟨index, hi⟩

/-- The row in the statement's bracketed natural-list syntax,
represented by its official three-bit alphabet encoding. -/
noncomputable def radialPairingPublicRowProgram :
    Program ℕ (List ℕ)
      unaryNatBitEncoding
      Undec.Core.Holant.Bridge.bitizedNaturalListEncoding :=
  Undec.Core.Holant.Bridge.naturalListSerializerProgram.comp
    radialPairingRowProgram

@[simp] theorem radialPairingPublicRowProgram_run (k : ℕ) :
    radialPairingPublicRowProgram.run k =
      radialPairingRowProgram.run k := rfl

theorem radialPairingPublicRowProgram_officialBits
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Bridge.bitizedNaturalListEncoding.encode
        (radialPairingPublicRowProgram.run k) =
      Undec.Core.Holant.Bridge.encodeAlphabetWord
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat
          (radialTileArithmeticTables k hk).2) := by
  rw [radialPairingPublicRowProgram_run,
    radialPairingRowProgram_table k hk]
  rfl

/-- A bound on the physical bit length of the complete pairing row. -/
theorem radialPairingRowProgram_size_le
    (k : ℕ) (hk : 0 < k) :
    (listBitEncoding N).size (radialPairingRowProgram.run k) ≤
      2 * (RadialTileDartCount k *
        (RadialTileDartCount k + 1) + 1) := by
  rw [radialPairingRowProgram_table k hk]
  let n := RadialTileDartCount k
  have hentries :
      ∀ value ∈ (radialTileArithmeticTables k hk).2,
        (N).size value ≤ n := by
    intro value hmem
    have hlt :=
      (radialTileArithmeticTables_entries_lt k hk).2 value hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self value
    omega
  have hsize := listBitEncoding_size_le N
    (radialTileArithmeticTables k hk).2 n hentries
  rw [(radialTileArithmeticTables_lengths k hk).2] at hsize
  exact hsize

/-- A quartic bound in the source unary-width word length. -/
theorem radialPairingRowProgram_sourceSize_le
    (k : ℕ) (hk : 0 < k) :
    (listBitEncoding N).size (radialPairingRowProgram.run k) ≤
      550 * (unaryNatBitEncoding.size k + 1) ^ 4 := by
  let n := RadialTileDartCount k
  have hn : n ≤ 16 * (k + 1) ^ 2 := by
    dsimp [n]
    rw [radialTileDartCount_eq k hk]
    nlinarith
  have hnp : n + 1 ≤ 17 * (k + 1) ^ 2 := by
    have hsq : 1 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  have hmul := Nat.mul_le_mul hn hnp
  have hpoly :
      16 * (k + 1) ^ 2 * (17 * (k + 1) ^ 2) =
        272 * (k + 1) ^ 4 := by ring
  rw [hpoly] at hmul
  have hpow : 1 ≤ (k + 1) ^ 4 := by nlinarith
  have hword :
      2 * (n * (n + 1) + 1) ≤
        550 * (k + 1) ^ 4 := by omega
  have hsource : k + 1 ≤ unaryNatBitEncoding.size k + 1 := by
    have := value_le_unaryNatBitEncoding_size k
    omega
  have hsourcePower :
      (k + 1) ^ 4 ≤
        (unaryNatBitEncoding.size k + 1) ^ 4 :=
    Nat.pow_le_pow_left hsource 4
  exact (radialPairingRowProgram_size_le k hk).trans
    (hword.trans (Nat.mul_le_mul_left 550 hsourcePower))

private theorem statementNaturalList_length_le_framed
    (values : List ℕ) :
    (Undec.Core.Holant.Statement.encodeList
      Undec.Core.Holant.Statement.encodeNat values).length ≤
      (listBitEncoding N).size values := by
  induction values with
  | nil =>
      simp [Undec.Core.Holant.Statement.encodeList_length,
        listBitEncoding_size, listEncodingTokenCount]
  | cons value values ih =>
      rw [Undec.Core.Holant.Statement.encodeList_length_cons,
        listBitEncoding_size, listEncodingTokenCount]
      rw [listBitEncoding_size] at ih
      have hvalue :
          (Undec.Core.Holant.Statement.encodeNat value).length =
            (N).size value := by
        exact
          Undec.Core.Holant.Bridge.encodeNat_length_eq_natBitEncoding_size value
      omega

/-- A quartic source-word bound for the serialized public pairing row. -/
theorem radialPairingPublicRowProgram_sourceSize_le
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Bridge.bitizedNaturalListEncoding.size
        (radialPairingPublicRowProgram.run k) ≤
      1650 * (unaryNatBitEncoding.size k + 1) ^ 4 := by
  rw [radialPairingPublicRowProgram_run]
  have hlist := statementNaturalList_length_le_framed
    (radialPairingRowProgram.run k)
  have hraw := radialPairingRowProgram_sourceSize_le k hk
  simp only [Undec.Core.Holant.Bridge.bitizedNaturalListEncoding,
    Undec.Core.Holant.Bridge.bitizedEncoding_size]
  omega

end Undec.Core.Holant.Problem
