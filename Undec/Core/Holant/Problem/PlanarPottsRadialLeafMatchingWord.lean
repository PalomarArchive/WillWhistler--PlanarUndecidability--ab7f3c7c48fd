module

public import Undec.Core.Holant.Problem.PlanarPottsRadialLeafMatchingTables
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend

/-!
# Public word from joined radial map tables

The numeric corner-list printer retains the two successor rows.
Length and append form the canonical public fields, which the Potts
serializer prints in the official statement alphabet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Source" => prodBitEncoding Rows (listBitEncoding Sites)

/-- Count the rotation row and append both complete numeric tables. -/
noncomputable def rawTablesFieldsProgram :
    Program (List ℕ × List ℕ) (ℕ × List ℕ)
      Rows (prodBitEncoding N NL) :=
  ((lengthFramedList N).comp
    (projectFirst NL NL)).fanout
      (appendFramedList N)

@[simp] theorem rawTablesFieldsProgram_run
    (rows : List ℕ × List ℕ) :
    rawTablesFieldsProgram.run rows =
      (rows.1.length, rows.1 ++ rows.2) := by
  rcases rows with ⟨rotation, pairing⟩
  simp [rawTablesFieldsProgram]

/-- Standard TM2 public-word serializer for any two framed numeric
successor rows. -/
noncomputable def rawTablesWordProgram :
    Program (List ℕ × List ℕ)
      (List Undec.Core.Holant.Statement.Alphabet)
      Rows Undec.Core.Holant.Bridge.alphabetWordBitEncoding :=
  publicFieldsWord.comp rawTablesFieldsProgram

/-- Certified planar-map tables serialize to the exact official input
word. -/
theorem rawTablesWordProgram_correct
    (input : PlanarPottsInput) :
    rawTablesWordProgram.run (rawPottsTables input.val) =
      encodePlanarPottsInput input := by
  change publicFieldsWord.run
    (rawTablesFieldsProgram.run (rawPottsTables input.val)) = _
  rw [rawTablesFieldsProgram_run]
  simp [rawPottsTables, publicFieldsWord_run,
    encodePlanarPottsInput]

/-- Costed list of numeric corner joins followed by official public
word serialization. -/
noncomputable def leafMatchingWordFromRowsProgram :
    Program ((List ℕ × List ℕ) × List (ℕ × ℕ))
      (List Undec.Core.Holant.Statement.Alphabet)
      Source Undec.Core.Holant.Bridge.alphabetWordBitEncoding :=
  rawTablesWordProgram.comp vertexCornerListCappedTablesProgram

/-- A certified joined radial map is printed as its exact official
planar Potts input word from the repeated-base rows and pair list. -/
theorem radialLeafMatchingWordFromRowsProgram_correct
    (k count : ℕ) (hk : 0 < k)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount))
    (hplane :
      ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs).IsPlane) :
    leafMatchingWordFromRowsProgram.run
      (radialRepeatedTileTablesProgram.run (k, count),
        pairs.map fun pair => (pair.1.val, pair.2.val)) =
      encodePlanarPottsInput
        ⟨(repeatedRadialTileMapCode k hk count).joinLeafPairs pairs,
          hplane⟩ := by
  change rawTablesWordProgram.run
    (vertexCornerListCappedTablesProgram.run
      (radialRepeatedTileTablesProgram.run (k, count),
        pairs.map fun pair => (pair.1.val, pair.2.val))) = _
  rw [radialLeafMatchingTablesProgram_correct k count hk pairs]
  exact rawTablesWordProgram_correct
    ⟨(repeatedRadialTileMapCode k hk count).joinLeafPairs pairs,
      hplane⟩

theorem leafMatchingWordFromRowsProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Source Undec.Core.Holant.Bridge.alphabetWordBitEncoding
      leafMatchingWordFromRowsProgram.run :=
  leafMatchingWordFromRowsProgram.polytime

/-- The final official word has quadratic length in its dart count. -/
theorem radialLeafMatchingWordFromRowsProgram_size_le
    (k count : ℕ) (hk : 0 < k)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount))
    (hplane :
      ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs).IsPlane) :
    Undec.Core.Holant.Bridge.alphabetWordBitEncoding.size
      (leafMatchingWordFromRowsProgram.run
        (radialRepeatedTileTablesProgram.run (k, count),
          pairs.map fun pair => (pair.1.val, pair.2.val))) ≤
      3 * (2 * (count * RadialTileDartCount k + 1) ^ 2 + 4) := by
  rw [radialLeafMatchingWordFromRowsProgram_correct
    k count hk pairs hplane,
    Undec.Core.Holant.Bridge.alphabetWordBitEncoding_size]
  have h := encodePlanarPottsInput_length_le_dartCount
    (⟨(repeatedRadialTileMapCode k hk count).joinLeafPairs pairs,
      hplane⟩ : PlanarPottsInput)
  simp only [MapCode.joinLeafPairs_dartCount,
    repeatedRadialTileMapCode_dartCount] at h
  exact Nat.mul_le_mul_left 3 h

/-- A traced leaf matching on at least one tile is a certified plane
input when its final map is connected. -/
def radialJoinedPlanarInput
    (k count : ℕ) (hk : 0 < k) (hcount : 0 < count)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount))
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk count) pairs)
    (hconnected :
      ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs).Connected) :
    PlanarPottsInput := by
  let base := repeatedRadialTileMapCode k hk count
  let joined := base.joinLeafPairs pairs
  have hplanar : joined.IsPlanar :=
    base.joinLeafPairs_isPlanar
      (repeatedRadialTileMapCode_isPlanar k hk count)
      pairs htrace
  have htile : 0 < RadialTileDartCount k :=
    (radialTileArithmeticMapCode_isPlane k hk).2.1
  have hnonempty : 0 < joined.dartCount := by
    change 0 < (base.joinLeafPairs pairs).dartCount
    rw [MapCode.joinLeafPairs_dartCount,
      repeatedRadialTileMapCode_dartCount]
    exact Nat.mul_pos hcount htile
  exact ⟨joined,
    (joined.isPlanar_iff_isPlane_of_connected hconnected
      hnonempty).mp hplanar⟩

/-- The source-specific face/component trace and final connectedness
discharge the public serializer's plane-map certificate. -/
theorem radialLeafMatchingWordFromRowsProgram_of_trace
    (k count : ℕ) (hk : 0 < k) (hcount : 0 < count)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount))
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk count) pairs)
    (hconnected :
      ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs).Connected) :
    leafMatchingWordFromRowsProgram.run
      (radialRepeatedTileTablesProgram.run (k, count),
        pairs.map fun pair => (pair.1.val, pair.2.val)) =
      encodePlanarPottsInput
        (radialJoinedPlanarInput k count hk hcount pairs
          htrace hconnected) := by
  exact radialLeafMatchingWordFromRowsProgram_correct
    k count hk pairs
    (radialJoinedPlanarInput k count hk hcount pairs
      htrace hconnected).property

end Undec.Core.Holant.Problem.Potts
