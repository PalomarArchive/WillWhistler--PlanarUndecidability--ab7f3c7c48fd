module

public import Undec.Core.Holant.Problem.PlanarPottsRadialArithmeticMapCode
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.UnaryMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Mathlib.Tactic

/-!
# Physical rotation-table entry for the radial tile

The input supplies a binary width and a binary dart number. The program
uses only certified binary arithmetic, comparisons, finite Boolean gates,
and selection. The output is one rotation-table entry in the arithmetic
numbering of the full radial tile.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "B" => boolBitEncoding
local notation "Input" => prodBitEncoding N N

/-- The inserted red corner read from an arithmetic vertex number. -/
def radialRotationNumericSide (k vertex : ℕ) : Bool :=
  decide (vertex < 4 * k) ||
    (decide (vertex < 2 * k * k + 2 * k) &&
      decide (((vertex - 4 * k) / 2) % k < k - 1))

/-- Arithmetic rotation entry, total also outside the tile's dart range. -/
def radialRotationEntryNumber (k dart : ℕ) : ℕ :=
  let vertex := dart / 3
  let mode := dart % 3
  let side := radialRotationNumericSide k vertex
  let newMode := (mode + if side then 2 else 1) % 3
  if vertex < 4 * k * k then dart - mode + newMode else dart

/-- Standard two-tape machine for one arithmetic rotation-table entry. -/
noncomputable def radialRotationEntryProgram :
    Program (ℕ × ℕ) ℕ Input N := by
  let width : Program (ℕ × ℕ) ℕ Input N :=
    projectFirst N N
  let dart : Program (ℕ × ℕ) ℕ Input N :=
    projectSecond N N
  let two : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 2
  let three : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 3
  let one : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 1
  let twoK := add.comp (width.fanout width)
  let fourK := add.comp (twoK.fanout twoK)
  let kSquared := multiplication.comp (width.fanout width)
  let twoKSquared := add.comp (kSquared.fanout kSquared)
  let fourKSquared := add.comp (twoKSquared.fanout twoKSquared)
  let middleLimit := add.comp (twoKSquared.fanout twoK)
  let vertexMode := naturalDivMod.comp (dart.fanout three)
  let vertex := (projectFirst N N).comp vertexMode
  let mode := (projectSecond N N).comp vertexMode
  let left := lessThan.comp (vertex.fanout fourK)
  let middle := lessThan.comp (vertex.fanout middleLimit)
  let internal := subtract.comp (vertex.fanout fourK)
  let internalSite := (projectFirst N N).comp
    (naturalDivMod.comp (internal.fanout two))
  let siteColumn := (projectSecond N N).comp
    (naturalDivMod.comp (internalSite.fanout width))
  let kMinusOne := subtract.comp (width.fanout one)
  let beforeLast := lessThan.comp (siteColumn.fanout kMinusOne)
  let boolAnd := ofFiniteDomain (prodBitEncoding B B) B
    (fun values : Bool × Bool => values.1 && values.2)
  let boolOr := ofFiniteDomain (prodBitEncoding B B) B
    (fun values : Bool × Bool => values.1 || values.2)
  let side := boolOr.comp (left.fanout (boolAnd.comp
    (middle.fanout beforeLast)))
  let offset := (selectByBool N).comp
    (side.fanout (two.fanout one))
  let modePlusOffset := add.comp (mode.fanout offset)
  let newMode := (projectSecond N N).comp
    (naturalDivMod.comp (modePlusOffset.fanout three))
  let modeBase := subtract.comp (dart.fanout mode)
  let rotated := add.comp (modeBase.fanout newMode)
  let isMain := lessThan.comp (vertex.fanout fourKSquared)
  exact ((selectByBool N).comp
    (isMain.fanout (rotated.fanout dart))).transport
      (fun input => radialRotationEntryNumber input.1 input.2)
      (by
        rintro ⟨k, index⟩
        simp [radialRotationEntryNumber, radialRotationNumericSide,
          isMain, rotated,
          modeBase, newMode, modePlusOffset, offset,
          side, beforeLast, kMinusOne, siteColumn,
          internalSite, internal, middle, left,
          vertex, mode, vertexMode, middleLimit,
          fourKSquared, twoKSquared, kSquared,
          fourK, twoK, width, dart, two, three, one,
          boolAnd, boolOr,
          show k + k + (k + k) = 4 * k by omega,
          show k * k + k * k + (k + k) =
            2 * k * k + 2 * k by ring,
          show k * k + k * k + (k * k + k * k) =
            4 * k * k by ring])

@[simp] theorem radialRotationEntryProgram_run
    (k dart : ℕ) :
    radialRotationEntryProgram.run (k, dart) =
      radialRotationEntryNumber k dart := rfl

private theorem radialDartNumber_main (k : ℕ)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (radialTileDartNumberEquiv k (.inl (label, mode))).val =
      3 * (radialTileVertexNumberEquiv k label).val + mode.val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem radialDartNumber_leaf (k : ℕ)
    (port : RadialBoundaryPort k) :
    (radialTileDartNumberEquiv k (.inr port)).val =
      3 * RadialVertexDartCount k +
        (finProdFinEquiv port).val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem radialVertexNumber_boundary (k : ℕ)
    (port : RadialBoundaryPort k) :
    (radialTileVertexNumberEquiv k (.inl port)).val =
      (finProdFinEquiv port).val := by
  simp [radialTileVertexNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]

private theorem radialVertexNumber_horizontal (k : ℕ)
    (first : Fin (k - 1)) (second : Fin k) (side : Bool) :
    (radialTileVertexNumberEquiv k
      (.inr (.inl (first, second), side))).val =
      4 * k + 2 * (first.val * k + second.val) + side.toNat := by
  cases side <;>
    simp [radialTileVertexNumberEquiv,
      radialRedSiteNumberEquiv, finProdFinEquiv,
      finSumFinEquiv, finTwoEquiv] <;>
    ring

private theorem radialVertexNumber_vertical (k : ℕ)
    (first : Fin k) (second : Fin (k - 1)) (side : Bool) :
    (radialTileVertexNumberEquiv k
      (.inr (.inr (first, second), side))).val =
      4 * k + 2 * ((k - 1) * k + first.val * (k - 1) + second.val) +
        side.toNat := by
  cases side <;>
    simp [radialTileVertexNumberEquiv,
      radialRedSiteNumberEquiv, finProdFinEquiv,
      finSumFinEquiv, finTwoEquiv] <;>
    ring

private theorem radialVertexNumber_side (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialRotationNumericSide k
      (radialTileVertexNumberEquiv k label).val =
      radialTileRedSide label := by
  rcases label with port | ⟨site, half⟩
  · have hnum := radialVertexNumber_boundary k port
    have hlt : (finProdFinEquiv port).val < 4 * k :=
      (finProdFinEquiv port).isLt
    have hbound : port.2.val + k * port.1.val < 4 * k := by
      simpa [finProdFinEquiv] using hlt
    simp [radialRotationNumericSide, hnum,
      finProdFinEquiv, hbound, radialTileRedSide]
  · rcases site with ⟨a, b⟩ | ⟨a, b⟩
    · have hnum := radialVertexNumber_horizontal k a b half
      have hsite : a.val * k + b.val < (k - 1) * k := by
        simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using
          (finProdFinEquiv (a, b)).isLt
      have hsub : k - 1 + 1 = k := by omega
      have hhalf : half.toNat ≤ 1 := by cases half <;> decide
      have hmiddle :
          4 * k + 2 * (a.val * k + b.val) + half.toNat <
            2 * k * k + 2 * k := by
        nlinarith
      have hnotLeft :
          ¬(4 * k + 2 * (a.val * k + b.val) + half.toNat <
            4 * k) := by omega
      have hdiv :
          (4 * k + 2 * (a.val * k + b.val) + half.toNat -
            4 * k) / 2 = a.val * k + b.val := by
        omega
      have hmod : (a.val * k + b.val) % k = b.val := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt b.isLt]
      simp [radialRotationNumericSide, hnum,
        hnotLeft, hmiddle, hdiv, hmod,
        radialTileRedSide]
    · have hnum := radialVertexNumber_vertical k a b half
      have hsub : k - 1 + 1 = k := by omega
      have hnotMiddle :
          ¬(4 * k + 2 * ((k - 1) * k + a.val * (k - 1) + b.val) +
              half.toNat < 2 * k * k + 2 * k) := by
        nlinarith
      have hnotLeft :
          ¬(4 * k + 2 * ((k - 1) * k + a.val * (k - 1) + b.val) +
              half.toNat < 4 * k) := by omega
      simp [radialRotationNumericSide, hnum,
        hnotLeft, hnotMiddle, radialTileRedSide]

private theorem radialRotationEntryNumber_main
    (k v : ℕ) (mode : Fin 3)
    (hmain : v < 4 * k * k) (side : Bool)
    (hside : radialRotationNumericSide k v = side) :
    radialRotationEntryNumber k (3 * v + mode.val) =
      3 * v + (radialTileLocalRotate side mode).val := by
  have hdiv : (3 * v + mode.val) / 3 = v := by
    omega
  have hmod : (3 * v + mode.val) % 3 = mode.val := by
    omega
  unfold radialRotationEntryNumber
  simp only [hdiv, hmod, hmain, ite_eq_left]
  rw [hside]
  cases side <;> fin_cases mode <;>
    simp [radialTileLocalRotate]

private theorem radialVertexDartCount_eq_four_sq
    (k : ℕ) (hk : 0 < k) :
    RadialVertexDartCount k = 4 * k * k := by
  dsimp [RadialVertexDartCount, RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

/-- The physical entry program computes the rotation of the numbered
full radial tile at every valid dart. -/
theorem radialRotationEntryProgram_mapCode
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    radialRotationEntryProgram.run (k, dart.val) =
      ((radialTileArithmeticMapCode k hk).rotation dart).val := by
  rw [radialRotationEntryProgram_run]
  obtain ⟨typed, rfl⟩ :=
    (radialTileDartNumberEquiv k).surjective dart
  have hvertexCount := radialVertexDartCount_eq_four_sq k hk
  rcases typed with ⟨label, mode⟩ | port
  · rw [radialDartNumber_main]
    have hvertex :
        (radialTileVertexNumberEquiv k label).val <
          4 * k * k := by
      rw [← hvertexCount]
      exact (radialTileVertexNumberEquiv k label).isLt
    rw [radialRotationEntryNumber_main k
      (radialTileVertexNumberEquiv k label).val mode
      hvertex (radialTileRedSide label)
      (radialVertexNumber_side k hk label)]
    rw [← radialDartNumber_main,
      radialTileArithmeticMapCode_rotation_encode]
    rfl
  · rw [radialDartNumber_leaf]
    have hnotMain :
        ¬((3 * RadialVertexDartCount k +
            (finProdFinEquiv port).val) / 3 < 4 * k * k) := by
      rw [hvertexCount]
      omega
    simp only [radialRotationEntryNumber, hnotMain, ite_false]
    rw [← radialDartNumber_leaf,
      radialTileArithmeticMapCode_rotation_encode]
    rfl

/-- A main-dart output changes its number by at most two; a leaf output
is identical to its input number. -/
theorem radialRotationEntryNumber_le
    (k dart : ℕ) :
    radialRotationEntryNumber k dart ≤ dart + 2 := by
  change (if dart / 3 < 4 * k * k then
      dart - dart % 3 +
        (dart % 3 +
          if dart / 3 < 4 * k ||
              (dart / 3 < 2 * k * k + 2 * k &&
                ((dart / 3 - 4 * k) / 2) % k < k - 1)
          then 2 else 1) % 3
    else dart) ≤ dart + 2
  by_cases hmain : dart / 3 < 4 * k * k
  · simp only [ite_eq_left hmain]
    have hnew :
        (dart % 3 +
          if dart / 3 < 4 * k ||
              (dart / 3 < 2 * k * k + 2 * k &&
                ((dart / 3 - 4 * k) / 2) % k < k - 1)
          then 2 else 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega
  · simp [hmain]

/-- An input-paid unary width prints all arithmetic radial rotation entries
in public dart-number order. The row host reads the binary width once. -/
noncomputable def radialRotationRowProgram :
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
  exact (retainedWordRow radialRotationEntryProgram).comp
    (binaryWidth.fanout indices)

/-- The physical row contains exactly `12k²+4k` entries. -/
theorem radialRotationRowProgram_run (k : ℕ) :
    radialRotationRowProgram.run k =
      (List.range (12 * k * k + 4 * k)).map
        (radialRotationEntryNumber k) := by
  simp [radialRotationRowProgram]
  congr 1
  ring_nf

/-- At positive widths, the printed row is the official rotation table
of the certified planar arithmetic tile. -/
theorem radialRotationRowProgram_table
    (k : ℕ) (hk : 0 < k) :
    radialRotationRowProgram.run k =
      (radialTileArithmeticTables k hk).1 := by
  rw [radialRotationRowProgram_run,
    ← radialTileDartCount_eq k hk]
  change (List.range (RadialTileDartCount k)).map
      (radialRotationEntryNumber k) =
    List.ofFn (fun dart : Fin (RadialTileDartCount k) =>
      ((radialTileArithmeticMapCode k hk).rotation dart).val)
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hi : index < RadialTileDartCount k := by
      simpa using hleft
    simpa only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn, radialRotationEntryProgram_run] using
      radialRotationEntryProgram_mapCode k hk ⟨index, hi⟩

/-- The same printed row in the statement's bracketed natural-list
syntax, represented by its official three-bit alphabet encoding. -/
noncomputable def radialRotationPublicRowProgram :
    Program ℕ (List ℕ)
      unaryNatBitEncoding
      Undec.Core.Holant.Bridge.bitizedNaturalListEncoding :=
  Undec.Core.Holant.Bridge.naturalListSerializerProgram.comp
    radialRotationRowProgram

@[simp] theorem radialRotationPublicRowProgram_run (k : ℕ) :
    radialRotationPublicRowProgram.run k =
      radialRotationRowProgram.run k := rfl

theorem radialRotationPublicRowProgram_officialBits
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Bridge.bitizedNaturalListEncoding.encode
        (radialRotationPublicRowProgram.run k) =
      Undec.Core.Holant.Bridge.encodeAlphabetWord
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat
          (radialTileArithmeticTables k hk).1) := by
  rw [radialRotationPublicRowProgram_run,
    radialRotationRowProgram_table k hk]
  rfl

/-- The unary source width has an explicit polynomial bound on the
physical number of bits in the produced rotation row. -/
theorem radialRotationRowProgram_size_le
    (k : ℕ) (hk : 0 < k) :
    (listBitEncoding N).size (radialRotationRowProgram.run k) ≤
      2 * (RadialTileDartCount k *
        (RadialTileDartCount k + 1) + 1) := by
  rw [radialRotationRowProgram_table k hk]
  let n := RadialTileDartCount k
  have hentries :
      ∀ value ∈ (radialTileArithmeticTables k hk).1,
        (N).size value ≤ n := by
    intro value hmem
    have hlt :=
      (radialTileArithmeticTables_entries_lt k hk).1 value hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self value
    omega
  have hsize := listBitEncoding_size_le N
    (radialTileArithmeticTables k hk).1 n hentries
  rw [(radialTileArithmeticTables_lengths k hk).1] at hsize
  exact hsize

/-- A quartic source-word bound for the complete framed row. -/
theorem radialRotationRowProgram_sourceSize_le
    (k : ℕ) (hk : 0 < k) :
    (listBitEncoding N).size (radialRotationRowProgram.run k) ≤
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
  exact (radialRotationRowProgram_size_le k hk).trans
    (hword.trans (Nat.mul_le_mul_left 550 hsourcePower))

end Undec.Core.Holant.Problem
