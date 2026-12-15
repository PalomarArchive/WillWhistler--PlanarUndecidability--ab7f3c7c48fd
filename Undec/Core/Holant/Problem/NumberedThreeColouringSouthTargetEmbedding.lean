module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthBoundaryCapErasure
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWordNodup

/-!
# Embed symbolic east/west targets into physical south-boundary labels

The symbolic active-word calculations use `Target.east row column` and
`Target.west row column`. For a valid lower-triangular cell these are
the east and west compact boundary points of its unique physical
740-dart crossing. A default label makes the function total; all
source-paid active words contain only valid targets, where the
function is injective.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringEastActiveWord

def validTarget (graph : NumberedThreeColouringGraph) : Target → Prop
  | .east row column => column < row ∧ row < graph.vertexCount
  | .west row column => column < row ∧ row < graph.vertexCount

noncomputable def targetBoundary
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount) :
    Target → SouthBoundary graph
  | .east row column =>
      (if h : column < row ∧ row < graph.vertexCount then
        crossingIndex graph row column h
      else crossingIndex graph 1 0 ⟨by omega, by omega⟩,
        crossingSignalPosition 2)
  | .west row column =>
      (if h : column < row ∧ row < graph.vertexCount then
        crossingIndex graph row column h
      else crossingIndex graph 1 0 ⟨by omega, by omega⟩,
        crossingSignalPosition 0)

theorem targetBoundary_east_valid
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hvalid : column < row ∧ row < graph.vertexCount) :
    targetBoundary graph hbase (.east row column) =
      (crossingIndex graph row column hvalid,
        crossingSignalPosition 2) := by
  simp [targetBoundary, hvalid]

theorem targetBoundary_west_valid
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hvalid : column < row ∧ row < graph.vertexCount) :
    targetBoundary graph hbase (.west row column) =
      (crossingIndex graph row column hvalid,
        crossingSignalPosition 0) := by
  simp [targetBoundary, hvalid]

theorem targetBoundary_injOn_valid
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (first second : Target)
    (hfirst : validTarget graph first)
    (hsecond : validTarget graph second)
    (heq : targetBoundary graph hbase first =
      targetBoundary graph hbase second) : first = second := by
  cases first with
  | east row column =>
      cases second with
      | east otherRow otherColumn =>
          have hblock := congrArg Prod.fst heq
          simp only [targetBoundary_east_valid graph hbase row column hfirst,
            targetBoundary_east_valid graph hbase otherRow otherColumn hsecond] at hblock
          have hcoords := congrArg
            (fun block : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
              (graphHalfMatrixScheduleProgram.run graph)[block.val].1) hblock
          rw [crossingIndex_coordinate graph row column hfirst,
            crossingIndex_coordinate graph otherRow otherColumn hsecond] at hcoords
          simp only [Prod.mk.injEq] at hcoords
          rcases hcoords with ⟨rfl, rfl⟩
          rfl
      | west otherRow otherColumn =>
          have hside := congrArg Prod.snd heq
          simp [targetBoundary_east_valid graph hbase row column hfirst,
            targetBoundary_west_valid graph hbase otherRow otherColumn hsecond,
            crossingSignalPosition] at hside
  | west row column =>
      cases second with
      | east otherRow otherColumn =>
          have hside := congrArg Prod.snd heq
          simp [targetBoundary_west_valid graph hbase row column hfirst,
            targetBoundary_east_valid graph hbase otherRow otherColumn hsecond,
            crossingSignalPosition] at hside
      | west otherRow otherColumn =>
          have hblock := congrArg Prod.fst heq
          simp only [targetBoundary_west_valid graph hbase row column hfirst,
            targetBoundary_west_valid graph hbase otherRow otherColumn hsecond] at hblock
          have hcoords := congrArg
            (fun block : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
              (graphHalfMatrixScheduleProgram.run graph)[block.val].1) hblock
          rw [crossingIndex_coordinate graph row column hfirst,
            crossingIndex_coordinate graph otherRow otherColumn hsecond] at hcoords
          simp only [Prod.mk.injEq] at hcoords
          rcases hcoords with ⟨rfl, rfl⟩
          rfl

theorem eastRun_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hcolumn : column < row)
    (target : Target)
    (hmem : target ∈ eastRun graph.vertexCount row column) :
    validTarget graph target := by
  unfold eastRun at hmem
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨offset, hoffset, heq⟩ := List.mem_range'.mp hindex
  change column < index ∧ index < graph.vertexCount
  omega

theorem westRun_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hcolumn : column < row)
    (target : Target)
    (hmem : target ∈ westRun graph.vertexCount row column) :
    validTarget graph target := by
  have hforward : target ∈
      (List.range' row (graph.vertexCount - row)).map (Target.west · column) := by
    simpa [westRun] using hmem
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hforward
  obtain ⟨offset, hoffset, heq⟩ := List.mem_range'.mp hindex
  change column < index ∧ index < graph.vertexCount
  omega

theorem fullColumn_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hcolumn : column < row)
    (target : Target)
    (hmem : target ∈ fullColumn graph.vertexCount row column) :
    validTarget graph target := by
  rcases List.mem_append.mp hmem with heast | hwest
  · exact eastRun_validTarget graph row column hcolumn target heast
  · exact westRun_validTarget graph row column hcolumn target hwest

theorem physicalFullColumn_nodup
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hcolumn : column < row) :
    ((fullColumn graph.vertexCount row column).map
      (targetBoundary graph hbase)).Nodup := by
  apply List.Nodup.map_on
  · intro first hfirst second hsecond heq
    exact targetBoundary_injOn_valid graph hbase first second
      (fullColumn_validTarget graph row column hcolumn first hfirst)
      (fullColumn_validTarget graph row column hcolumn second hsecond)
      heq
  · exact fullColumn_nodup graph.vertexCount row column

theorem descendingColumns_validTarget
    (graph : NumberedThreeColouringGraph)
    (row low count : ℕ)
    (hbound : low + count ≤ row)
    (target : Target)
    (hmem : target ∈ descendingColumns graph.vertexCount row low count) :
    validTarget graph target := by
  induction count with
  | zero =>
      simp [descendingColumns] at hmem
  | succ count ih =>
      change target ∈ fullColumn graph.vertexCount row (low + count) ++
        descendingColumns graph.vertexCount row low count at hmem
      rcases List.mem_append.mp hmem with hhead | htail
      · exact fullColumn_validTarget graph row (low + count)
          (by omega) target hhead
      · exact ih (by omega) htail

theorem partialColumn_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hbound : column + 2 ≤ row)
    (target : Target)
    (hmem : target ∈ partialColumn graph.vertexCount row column) :
    validTarget graph target := by
  by_cases hzero : column = 0
  · subst column
    have hrun : target ∈ eastRun graph.vertexCount row 0 := by
      simpa [partialColumn] using hmem
    exact eastRun_validTarget graph row 0 (by omega) target hrun
  · have hparts : target ∈ eastRun graph.vertexCount row column ++
        westRun graph.vertexCount (row + 1) column := by
      simpa [partialColumn, hzero] using hmem
    rcases List.mem_append.mp hparts with heast | hwest
    · exact eastRun_validTarget graph row column (by omega) target heast
    · exact westRun_validTarget graph (row + 1) column
        (by omega) target hwest

theorem lowerTail_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hbound : column + 2 ≤ row)
    (target : Target)
    (hmem : target ∈ lowerTail graph.vertexCount row column) :
    validTarget graph target := by
  cases column with
  | zero =>
      simp [lowerTail] at hmem
  | succ column =>
      have hparts : target ∈
          descendingColumns graph.vertexCount (row + 1) 1 column ++
            eastRun graph.vertexCount (row + 1) 0 := by
        simpa [lowerTail] using hmem
      rcases List.mem_append.mp hparts with hdesc | heast
      · exact descendingColumns_validTarget graph (row + 1) 1 column
          (by omega) target hdesc
      · exact eastRun_validTarget graph (row + 1) 0
          (by omega) target heast

theorem higherTail_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hbound : column + 2 ≤ row)
    (target : Target)
    (hmem : target ∈ higherTail graph.vertexCount row column) :
    validTarget graph target := by
  exact descendingColumns_validTarget graph row (column + 1)
    (row - column - 2) (by omega) target hmem

theorem activeWord_validTarget
    (graph : NumberedThreeColouringGraph)
    (row column : ℕ)
    (hbound : column + 2 ≤ row)
    (target : Target)
    (hmem : target ∈ activeWord graph.vertexCount row column) :
    validTarget graph target := by
  rcases List.mem_append.mp hmem with hfirst | hhigher
  · rcases List.mem_append.mp hfirst with hpartial | hlower
    · exact partialColumn_validTarget graph row column hbound target hpartial
    · exact lowerTail_validTarget graph row column hbound target hlower
  · exact higherTail_validTarget graph row column hbound target hhigher

theorem newColumnWord_validTarget
    (graph : NumberedThreeColouringGraph)
    (row : ℕ) (hrow : 2 ≤ row)
    (target : Target)
    (hmem : target ∈ newColumnWord graph.vertexCount row) :
    validTarget graph target := by
  rcases List.mem_append.mp hmem with heast | hwest
  · exact eastRun_validTarget graph (row + 1) (row - 1)
      (by omega) target heast
  · exact westRun_validTarget graph row (row - 1)
      (by omega) target hwest

theorem physicalActiveWord_nodup
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hbound : column + 2 ≤ row) :
    ((activeWord graph.vertexCount row column).map
      (targetBoundary graph hbase)).Nodup := by
  apply List.Nodup.map_on
  · intro first hfirst second hsecond heq
    exact targetBoundary_injOn_valid graph hbase first second
      (activeWord_validTarget graph row column hbound first hfirst)
      (activeWord_validTarget graph row column hbound second hsecond)
      heq
  · exact activeWord_nodup graph.vertexCount row column

theorem physicalNewColumnWord_nodup
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row : ℕ) (hrow : 2 ≤ row) :
    ((newColumnWord graph.vertexCount row).map
      (targetBoundary graph hbase)).Nodup := by
  apply List.Nodup.map_on
  · intro first hfirst second hsecond heq
    exact targetBoundary_injOn_valid graph hbase first second
      (newColumnWord_validTarget graph row hrow first hfirst)
      (newColumnWord_validTarget graph row hrow second hsecond)
      heq
  · exact newColumnWord_nodup graph.vertexCount row

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
