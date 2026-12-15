module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListSize
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold

/-!
# Source-paid disjoint sum of an arbitrary list of component maps

The program reads one initial pair of raw rotation/pairing tables and a
framed list of further pairs, shifts and appends each component, and
returns the exact tables of their numbered disjoint sum. A physical
quadratic cap controls every prefix and resets malformed inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Source" => prodBitEncoding Rows (listBitEncoding Rows)
local notation "Capped" => prodBitEncoding unaryNatBitEncoding Rows

/-- Polynomial-time standard-TM2 fold of physical component tables. -/
noncomputable def disjointSumListCappedTablesProgram :
    Program ((List ℕ × List ℕ) × List (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source Rows := by
  let cap : Program _ ℕ Source unaryNatBitEncoding :=
    physicalMonomialBudget Source 100 2
  let initial : Program _ (List ℕ × List ℕ) Source Rows :=
    projectFirst Rows (listBitEncoding Rows)
  let entries : Program _ (List (List ℕ × List ℕ)) Source
      (listBitEncoding Rows) :=
    projectSecond Rows (listBitEncoding Rows)
  let prepared : Program _ ((ℕ × (List ℕ × List ℕ)) ×
      List (List ℕ × List ℕ)) Source
      (prodBitEncoding Capped (listBitEncoding Rows)) :=
    (cap.fanout initial).fanout entries
  let folded : Program _ (ℕ × (List ℕ × List ℕ)) Source Capped :=
    (cappedThreadFold Rows Rows disjointSumTablesProgram
      ([], [])).comp prepared
  exact (projectSecond unaryNatBitEncoding Rows).comp folded

/-- On a list of actual map tables, the capped fold never resets and
returns the literal numbered disjoint-sum tables. No connectivity or
planarity hypothesis is needed for this numeric equality. -/
theorem disjointSumListCappedTablesProgram_correct
    (head : MapCode) (tail : List MapCode) :
    disjointSumListCappedTablesProgram.run
      (rawPottsTables head, tail.map rawPottsTables) =
      rawPottsTables (disjointSumList head tail) := by
  let cap := 100 * ((Source).size
    (rawPottsTables head, tail.map rawPottsTables) + 1) ^ 2
  change ((cappedThreadFold Rows Rows
    disjointSumTablesProgram ([], [])).run
      ((cap, rawPottsTables head),
        tail.map rawPottsTables)).2 = _
  rw [cappedThreadFold_run_of_prefixBound]
  · simpa only [Complexity.TM2ThreadedListFold.foldWords, disjointSumTablesProgram_run] using
      disjointSumList_numericTables head tail
  · intro consumed remaining hsplit
    exact disjointSumList_prefixSize_le_source
      head tail consumed remaining hsplit

/-- The same writer produces the initial componentwise planar forest
from any finite list of connected plane hosts. -/
theorem disjointSumListCappedTablesProgram_hosts_correct
    (head : PlanarPottsInput) (tail : List PlanarPottsInput) :
    disjointSumListCappedTablesProgram.run
      (numericPottsTables head, tail.map numericPottsTables) =
      rawPottsTables (disjointSumForest head tail).toCode := by
  have htail : (tail.map Subtype.val).map rawPottsTables =
      tail.map numericPottsTables := by
    rw [List.map_map]
    rfl
  rw [← htail, disjointSumForest_toCode]
  exact disjointSumListCappedTablesProgram_correct
    head.val (tail.map Subtype.val)

end Undec.Core.Holant.Problem.Potts
