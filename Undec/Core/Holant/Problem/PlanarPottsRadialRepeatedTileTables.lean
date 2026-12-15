module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedTiles
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialTilePublicWordProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat
public import Undec.Core.Holant.Complexity.Structured.Constant

/-!
# Physical table fold for repeated radial tiles

The existing source-paid disjoint-sum table machine combines one empty
head and a list of complete radial-tile tables. The semantic result is
the numbered repeated map used by leaf matching.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding

/-- Print the two numeric rows of one radial tile. -/
noncomputable def radialTileRawRowsProgram :
    Program ℕ (List ℕ × List ℕ) U Rows :=
  radialRotationRowProgram.fanout radialPairingRowProgram

theorem radialTileRawRowsProgram_correct
    (k : ℕ) (hk : 0 < k) :
    radialTileRawRowsProgram.run k =
      radialTileArithmeticTables k hk := by
  simp [radialTileRawRowsProgram,
    radialRotationRowProgram_table k hk,
    radialPairingRowProgram_table k hk]

/-- Repeat one framed pair of complete tile rows, once for each
physical unary count marker. -/
noncomputable def radialTileRowsReplicateProgram :
    Program ((List ℕ × List ℕ) × ℕ)
      (List (List ℕ × List ℕ))
      (prodBitEncoding Rows U) (listBitEncoding Rows) :=
  (retainedWordRow (projectFirst Rows unitBitEncoding)).comp
    ((Program.identity Rows).parallel unaryMarkers)

@[simp] theorem radialTileRowsReplicateProgram_run
    (rows : List ℕ × List ℕ) (count : ℕ) :
    radialTileRowsReplicateProgram.run (rows, count) =
      List.replicate count rows := by
  simp [radialTileRowsReplicateProgram, unaryMarkers]

/-- Repeated numeric rows are folded from an empty head and a
physically supplied tile row plus unary copy count. -/
noncomputable def radialRepeatedTablesFromRowsProgram :
    Program ((List ℕ × List ℕ) × ℕ)
      (List ℕ × List ℕ)
      (prodBitEncoding Rows U) Rows :=
  Potts.disjointSumListCappedTablesProgram.comp
    ((constant (prodBitEncoding Rows U) Rows ([], [])).fanout
      radialTileRowsReplicateProgram)

@[simp] theorem radialRepeatedTablesFromRowsProgram_run
    (rows : List ℕ × List ℕ) (count : ℕ) :
    radialRepeatedTablesFromRowsProgram.run (rows, count) =
      Potts.disjointSumListCappedTablesProgram.run
        (([], []), List.replicate count rows) := by
  simp [radialRepeatedTablesFromRowsProgram]

/-- A standard TM2 computes the two complete numeric tables of a
disjoint repeated radial tile base from unary width and unary tile
count. -/
noncomputable def radialRepeatedTileTablesProgram :
    Program (ℕ × ℕ) (List ℕ × List ℕ)
      (prodBitEncoding U U) Rows :=
  radialRepeatedTablesFromRowsProgram.comp
    (radialTileRawRowsProgram.parallel (Program.identity U))

private theorem foldl_replicate_snoc
    {α β : Type*} (f : β → α → β) (initial : β)
    (entry : α) (count : ℕ) :
    (List.replicate (count + 1) entry).foldl f initial =
      f ((List.replicate count entry).foldl f initial) entry := by
  have hreplicate :
      List.replicate (count + 1) entry =
        List.replicate count entry ++ [entry] := by
    rw [List.replicate_add]
    rfl
  rw [hreplicate, List.foldl_append]
  rfl

/-- The generic list fold and the repeated-tile map use identical
numbered disjoint sums. -/
theorem repeatedRadialTileMapCode_eq_disjointSumList
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    repeatedRadialTileMapCode k hk count =
      Potts.disjointSumList emptyRadialMapCode
        (List.replicate count (radialTileArithmeticMapCode k hk)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [repeatedRadialTileMapCode, ih]
      exact (foldl_replicate_snoc MapCode.disjointSum
        emptyRadialMapCode (radialTileArithmeticMapCode k hk)
        count).symm

/-- The source-paid numeric table fold returns the exact rotation and
pairing rows of the repeated positive-width tile map. -/
theorem repeatedRadialTile_tablesProgram_correct
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    Potts.disjointSumListCappedTablesProgram.run
      (Potts.rawPottsTables emptyRadialMapCode,
        List.replicate count (radialTileArithmeticTables k hk)) =
      Potts.rawPottsTables
        (repeatedRadialTileMapCode k hk count) := by
  have h := Potts.disjointSumListCappedTablesProgram_correct
    emptyRadialMapCode
    (List.replicate count (radialTileArithmeticMapCode k hk))
  simp only [List.map_replicate] at h
  rw [← repeatedRadialTileMapCode_eq_disjointSumList k hk count]
    at h
  exact h

/-- The composed unary-width and unary-count printer returns the
numbered repeated map's exact numeric tables. -/
theorem radialRepeatedTileTablesProgram_correct
    (k count : ℕ) (hk : 0 < k) :
    radialRepeatedTileTablesProgram.run (k, count) =
      Potts.rawPottsTables
        (repeatedRadialTileMapCode k hk count) := by
  change radialRepeatedTablesFromRowsProgram.run
      (radialTileRawRowsProgram.run k, count) = _
  rw [radialRepeatedTablesFromRowsProgram_run,
    radialTileRawRowsProgram_correct k hk]
  simpa [Potts.rawPottsTables, emptyRadialMapCode] using
    repeatedRadialTile_tablesProgram_correct k hk count

/-- The repeated raw-table printer has a standard two-tape polynomial
time certificate in its unary width and unary tile-count encoding. -/
theorem radialRepeatedTileTablesProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      (prodBitEncoding U U) Rows
      radialRepeatedTileTablesProgram.run :=
  radialRepeatedTileTablesProgram.polytime

/-- Both printed rows have one entry per numbered dart. -/
theorem radialRepeatedTileTablesProgram_lengths
    (k count : ℕ) (hk : 0 < k) :
    (radialRepeatedTileTablesProgram.run (k, count)).1.length =
        count * RadialTileDartCount k ∧
      (radialRepeatedTileTablesProgram.run (k, count)).2.length =
        count * RadialTileDartCount k := by
  rw [radialRepeatedTileTablesProgram_correct k count hk]
  simp [Potts.rawPottsTables,
    repeatedRadialTileMapCode_dartCount]

/-- Every printed successor is a valid dart number of the repeated
map, including the empty repeated base. -/
theorem radialRepeatedTileTablesProgram_entries_lt
    (k count : ℕ) (hk : 0 < k) :
    (∀ value ∈ (radialRepeatedTileTablesProgram.run
        (k, count)).1,
      value < count * RadialTileDartCount k) ∧
    (∀ value ∈ (radialRepeatedTileTablesProgram.run
        (k, count)).2,
      value < count * RadialTileDartCount k) := by
  rw [radialRepeatedTileTablesProgram_correct k count hk]
  constructor
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    simpa only [repeatedRadialTileMapCode_dartCount] using
      ((repeatedRadialTileMapCode k hk count).rotation dart).isLt
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    simpa only [repeatedRadialTileMapCode_dartCount] using
      ((repeatedRadialTileMapCode k hk count).pairing dart).isLt

end Undec.Core.Holant.Problem
