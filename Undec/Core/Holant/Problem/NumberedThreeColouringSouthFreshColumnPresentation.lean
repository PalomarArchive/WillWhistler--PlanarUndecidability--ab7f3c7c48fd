module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthBoundaryColumnInvariant
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthColumnWordPresentation
public import Undec.Core.Holant.Source.PermutationMarkedWordDropSuffix

/-!
# Fresh-column return word after the south packet

The complete south-column word begins at the current row's east
target. The fresh word for a first east join omits that unused target.
Its exact marked first-return presentation is therefore the
drop-head restriction of the complete column presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringEastActiveWord

theorem physicalFreshColumn_decompose
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row : ℕ) (hrowMin : 2 ≤ row)
    (hrow : row < graph.vertexCount) :
    physicalFullColumn graph hbase (row - 1) =
      targetBoundary graph hbase (.east row (row - 1)) ::
        physicalNewColumnWord graph hbase row := by
  have hnext := eastRun_cons graph.vertexCount row (row - 1) hrow
  have hrowEq : row - 1 + 1 = row := by omega
  simp only [physicalFullColumn, physicalNewColumnWord,
    fullColumn, newColumnWord, hrowEq, hnext, List.map_append,
    List.map_cons]
  rfl

theorem graphSouthBoundaryPacket_freshColumn_firstReturn
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row : ℕ) (hrowMin : 2 ≤ row)
    (hrow : row < graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
    FirstReturnOnMarked boundary
      {point | point ∈ physicalNewColumnWord graph hbase row}
      (List.formPerm (physicalNewColumnWord graph hbase row)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
  let head := targetBoundary graph hbase (.east row (row - 1))
  let tail := physicalNewColumnWord graph hbase row
  have hcolumn : row - 1 + 1 < graph.vertexCount := by omega
  have hfull := graphSouthBoundaryPacket_fullColumn_firstReturn
    graph hbase (row - 1) hcolumn
  have hdecomp := physicalFreshColumn_decompose
    graph hbase row hrowMin hrow
  have hnodup := physicalFullColumn_nodup graph hbase
    (row - 1 + 1) (row - 1) (by omega)
  change (physicalFullColumn graph hbase (row - 1)).Nodup at hnodup
  rw [hdecomp] at hnodup
  have hfull' : FirstReturnOnMarked boundary
      {point | point ∈ head :: tail}
      (List.formPerm (head :: tail)) := by
    simpa only [hdecomp] using hfull
  exact FirstReturnOnMarked.dropHead_formPerm
    boundary head tail hnodup hfull'

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
