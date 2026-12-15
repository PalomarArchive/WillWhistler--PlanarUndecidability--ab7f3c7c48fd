module

public import Undec.Core.Holant.Source.MapFiniteLeafMatchingJoin
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerListProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedTileTables

/-!
# Numeric table compiler for finite leaf matching

The existing costed corner-list machine applies every pair to the
same numbered dart carrier. Its output is the exact table of the
finite leaf matching operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL

private theorem fixedDartJoinFold_eq_leafPairs
    {n : ℕ} (state : FixedDartMap n)
    (pairs : List (Fin n × Fin n)) :
    (state.joinFold pairs).val =
      state.val.joinLeafPairs
        (pairs.map fun pair =>
          (Fin.cast state.property.symm pair.1,
            Fin.cast state.property.symm pair.2)) := by
  induction pairs generalizing state with
  | nil => simp [FixedDartMap.joinFold]
  | cons pair rest ih =>
      simp only [FixedDartMap.joinFold, List.foldl_cons,
        List.map_cons, MapCode.joinLeafPairs_cons]
      exact ih (state.join pair)

/-- The source-paid numeric corner-list machine prints the rotation
and pairing rows after every specified leaf pair has been joined. -/
theorem leafMatchingTablesProgram_correct
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount)) :
    Potts.vertexCornerListCappedTablesProgram.run
      (Potts.rawPottsTables code,
        pairs.map fun pair => (pair.1.val, pair.2.val)) =
      Potts.rawPottsTables (code.joinLeafPairs pairs) := by
  let state : FixedDartMap code.dartCount := ⟨code, rfl⟩
  calc
    _ = (pairs.map fun pair =>
          (pair.1.val, pair.2.val)).foldl
        (fun tables site =>
          Potts.joinVertexNumericTables site.1 site.2 tables)
        (Potts.rawPottsTables code) :=
      Potts.vertexCornerListCappedTablesProgram_raw code _
    _ = Potts.rawPottsTables (state.joinFold pairs).val :=
      Potts.vertexCornerListNumericFold_raw state hwell pairs
    _ = Potts.rawPottsTables (code.joinLeafPairs pairs) := by
      rw [fixedDartJoinFold_eq_leafPairs state pairs]
      simp [state]

/-- Feeding the unary-dimension radial base writer into the generic
corner-list writer gives the exact joined map rows. -/
theorem radialLeafMatchingTablesProgram_correct
    (k count : ℕ) (hk : 0 < k)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount)) :
    Potts.vertexCornerListCappedTablesProgram.run
      (radialRepeatedTileTablesProgram.run (k, count),
        pairs.map fun pair => (pair.1.val, pair.2.val)) =
      Potts.rawPottsTables
        ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs) := by
  rw [radialRepeatedTileTablesProgram_correct k count hk]
  exact leafMatchingTablesProgram_correct
    (repeatedRadialTileMapCode k hk count)
    (repeatedRadialTileMapCode_isPlanar k hk count).1 pairs

/-- The physical joined tables have a quadratic bit bound in their
number of numbered darts, independently of the join order. -/
theorem radialLeafMatchingTablesProgram_size_le
    (k count : ℕ) (hk : 0 < k)
    (pairs : List
      (Fin (repeatedRadialTileMapCode k hk count).dartCount ×
        Fin (repeatedRadialTileMapCode k hk count).dartCount)) :
    (Rows).size
      (Potts.vertexCornerListCappedTablesProgram.run
        (radialRepeatedTileTablesProgram.run (k, count),
          pairs.map fun pair => (pair.1.val, pair.2.val))) ≤
      6 * (count * RadialTileDartCount k) *
        (count * RadialTileDartCount k + 1) + 7 := by
  rw [radialLeafMatchingTablesProgram_correct k count hk pairs]
  simpa only [MapCode.joinLeafPairs_dartCount,
    repeatedRadialTileMapCode_dartCount] using
    Potts.rawPottsTables_fixed_framedSize_le
      ((repeatedRadialTileMapCode k hk count).joinLeafPairs pairs)

end Undec.Core.Holant.Problem
