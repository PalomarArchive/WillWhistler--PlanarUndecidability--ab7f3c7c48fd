module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericJoin

/-!
# Exact raw numeric tables for a join-first crossover splice

The physical map has a fixed 72-dart cell and six rotation target
swaps. This module composes the already costed disjoint-sum, join,
and transfer table operations, without a planarity premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

/-- A six-join numeric updater. Old host occurrence darts and the two
stage-specific predecessors are supplied as binary numbers. The first
cell corner is a parameter; the other three contacts are 7, 25, 43. -/
def crossoverSpliceNumericTablesAtInputX
    (inputXCorner : ℕ)
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (hostTables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let offset := hostTables.1.length
  let summed := disjointSumNumericTables hostTables
    (rawPottsTables oneInThreeCrossoverIncidenceCode)
  let afterInputX := joinVertexNumericTables
    occurrenceX (offset + inputXCorner) summed
  let afterInputY := joinVertexNumericTables
    occurrenceY (offset + 7) afterInputX
  let afterOutputX := transferNumericTables
    predecessorX occurrenceX (offset + 25) afterInputY
  transferNumericTables
    predecessorY occurrenceY (offset + 43) afterOutputX

/-- The corrected literal splice uses outer-face first contact 61. -/
def crossoverSpliceNumericTables
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (hostTables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  crossoverSpliceNumericTablesAtInputX 61
    occurrenceX occurrenceY predecessorX predecessorY hostTables

private theorem oldDart_val {host : MapCode}
    (sites : CrossoverJoinFirstSites host)
    (dart : Fin host.dartCount) :
    (sites.oldDart dart).val = dart.val := rfl

private theorem cellDart_val {host : MapCode}
    (sites : CrossoverJoinFirstSites host)
    (dart : Fin 72) :
    (sites.cellDart dart).val = host.dartCount + dart.val := rfl

/-- Raw numeric tables after the actual physical splice, including
singleton variable cycles. Geometry is only needed later to certify
planarity of this map. -/
theorem crossoverSpliceNumericTables_raw
    (host : MapCode) (hwell : host.WellFormed)
    (sites : CrossoverJoinFirstSites host) :
    crossoverSpliceNumericTables
        sites.occurrenceX.val sites.occurrenceY.val
        sites.predecessorX.val sites.predecessorY.val
        (rawPottsTables host) =
      rawPottsTables sites.splice := by
  have hbefore : sites.before.WellFormed :=
    host.disjointSum_wellFormed oneInThreeCrossoverIncidenceCode
      hwell oneInThreeCrossoverIncidenceCode_wellFormed
  have hinputX : sites.afterInputX.WellFormed :=
    sites.before.joinVertexCorners_wellFormed hbefore _ _
  have hinputY : sites.afterInputY.WellFormed :=
    sites.afterInputX.joinVertexCorners_wellFormed hinputX _ _
  have houtputX : sites.afterOutputX.WellFormed :=
    sites.afterInputY.transferVertexDart_wellFormed hinputY _ _ _
  have hsum : disjointSumNumericTables
      (rawPottsTables host)
      (rawPottsTables oneInThreeCrossoverIncidenceCode) =
      rawPottsTables sites.before :=
    disjointSumNumericTables_raw host oneInThreeCrossoverIncidenceCode
  have hoffset : (rawPottsTables host).1.length = host.dartCount := by
    simp [rawPottsTables]
  have hx : joinVertexNumericTables sites.occurrenceX.val
      (host.dartCount + 61) (rawPottsTables sites.before) =
      rawPottsTables sites.afterInputX := by
    simpa [oldDart_val, cellDart_val,
      CrossoverJoinFirstSites.afterInputX] using
      joinVertexNumericTables_raw_any sites.before hbefore
        (sites.oldDart sites.occurrenceX) (sites.cellDart 61)
  have hy : joinVertexNumericTables sites.occurrenceY.val
      (host.dartCount + 7) (rawPottsTables sites.afterInputX) =
      rawPottsTables sites.afterInputY := by
    simpa [oldDart_val, cellDart_val,
      CrossoverJoinFirstSites.afterInputY] using
      joinVertexNumericTables_raw_any sites.afterInputX hinputX
        (sites.oldDart sites.occurrenceY) (sites.cellDart 7)
  have htx : transferNumericTables sites.predecessorX.val
      sites.occurrenceX.val (host.dartCount + 25)
      (rawPottsTables sites.afterInputY) =
      rawPottsTables sites.afterOutputX := by
    simpa [oldDart_val, cellDart_val,
      CrossoverJoinFirstSites.afterOutputX] using
      transferNumericTables_raw sites.afterInputY hinputY
        sites.predecessorX (sites.oldDart sites.occurrenceX)
        (sites.cellDart 25)
  have hty : transferNumericTables sites.predecessorY.val
      sites.occurrenceY.val (host.dartCount + 43)
      (rawPottsTables sites.afterOutputX) =
      rawPottsTables sites.splice := by
    simpa [oldDart_val, cellDart_val,
      CrossoverJoinFirstSites.splice] using
      transferNumericTables_raw sites.afterOutputX houtputX
        sites.predecessorY (sites.oldDart sites.occurrenceY)
        (sites.cellDart 43)
  unfold crossoverSpliceNumericTables
    crossoverSpliceNumericTablesAtInputX
  dsimp only
  rw [hoffset, hsum, hx, hy, htx, hty]

end Undec.Core.Holant.Problem.Potts
