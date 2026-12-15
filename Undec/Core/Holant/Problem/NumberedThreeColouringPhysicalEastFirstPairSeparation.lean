module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastFirstCompactSeparation
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalEastFirstReturnUpdate

/-!
# From one separated east pair to two separated return words

At the row-ending join, each of the active and fresh marked words
lies on a single compact face. It therefore suffices to separate the
actual east and west targets selected by that physical join.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringEastActiveWord
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

private theorem word_firstReturn_sameCycle
    {α : Type*} [DecidableEq α]
    (permutation : Equiv.Perm α) (word : List α)
    (hnodup : word.Nodup)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ word} (List.formPerm word))
    (first second : α)
    (hfirst : first ∈ word) (hsecond : second ∈ word) :
    permutation.SameCycle first second := by
  by_cases hlength : 2 ≤ word.length
  · exact hreturn.formPerm_sameCycle permutation word hnodup
      hlength first second hfirst hsecond
  · have hpositive : 0 < word.length := List.length_pos_of_mem hfirst
    have hone : word.length = 1 := by omega
    cases word with
    | nil => simp at hpositive
    | cons head tail =>
        cases tail with
        | nil =>
            simp only [List.mem_singleton] at hfirst hsecond
            subst first
            subst second
            exact Equiv.Perm.SameCycle.refl _ _
        | cons next rest => simp at hone

theorem physicalActiveWord_lastGap_separate_of_pairSeparated
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hlast : column + 2 = row)
    (permutation : Equiv.Perm (SouthBoundary graph))
    (hactive : FirstReturnOnMarked permutation
      {point | point ∈ physicalActiveWord graph hbase row column}
      (List.formPerm (physicalActiveWord graph hbase row column)))
    (hfresh : FirstReturnOnMarked permutation
      {point | point ∈ physicalNewColumnWord graph hbase row}
      (List.formPerm (physicalNewColumnWord graph hbase row)))
    (hpair : ¬permutation.SameCycle
      (targetBoundary graph hbase (.east row column))
      (targetBoundary graph hbase (.west row (column + 1)))) :
    ∀ first ∈ physicalActiveWord graph hbase row column,
      ∀ second ∈ physicalNewColumnWord graph hbase row,
        ¬permutation.SameCycle first second := by
  let active := physicalActiveWord graph hbase row column
  let fresh := physicalNewColumnWord graph hbase row
  let east := targetBoundary graph hbase (.east row column)
  let west := targetBoundary graph hbase (.west row (column + 1))
  have hwords := activeWord_lastGap_merge
    graph.vertexCount row column hrow hlast
  have heast : east ∈ active := by
    change targetBoundary graph hbase (.east row column) ∈
      (activeWord graph.vertexCount row column).map
        (targetBoundary graph hbase)
    apply List.mem_map.mpr
    exact ⟨.east row column, by rw [hwords.1]; simp, rfl⟩
  have hwest : west ∈ fresh := by
    change targetBoundary graph hbase (.west row (column + 1)) ∈
      (newColumnWord graph.vertexCount row).map
        (targetBoundary graph hbase)
    apply List.mem_map.mpr
    exact ⟨.west row (column + 1), by rw [hwords.2.1]; simp, rfl⟩
  have hactiveNodup := physicalActiveWord_nodup graph hbase
    row column (by omega)
  have hfreshNodup := physicalNewColumnWord_nodup graph hbase
    row (by omega)
  intro first hfirst second hsecond hcycle
  have hfirstCycle := word_firstReturn_sameCycle permutation active
    hactiveNodup hactive first east hfirst heast
  have hsecondCycle := word_firstReturn_sameCycle permutation fresh
    hfreshNodup hfresh second west hsecond hwest
  exact hpair (hfirstCycle.symm.trans (hcycle.trans hsecondCycle))

theorem physicalActiveWord_lastGap_firstReturnUpdate_of_pairSeparated
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hlast : column + 2 = row)
    (permutation : Equiv.Perm (SouthBoundary graph))
    (hactive : FirstReturnOnMarked permutation
      {point | point ∈ physicalActiveWord graph hbase row column}
      (List.formPerm (physicalActiveWord graph hbase row column)))
    (hfresh : FirstReturnOnMarked permutation
      {point | point ∈ physicalNewColumnWord graph hbase row}
      (List.formPerm (physicalNewColumnWord graph hbase row)))
    (hpair : ¬permutation.SameCycle
      (targetBoundary graph hbase (.east row column))
      (targetBoundary graph hbase (.west row (column + 1)))) :
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    FirstReturnOnMarked (swap east west * permutation)
      {point | point ∈ physicalActiveWord graph hbase (row + 1) 0}
      (List.formPerm (physicalActiveWord graph hbase (row + 1) 0)) := by
  exact physicalActiveWord_lastGap_firstReturnUpdate_of_separate
    graph hbase row column hrow hlast permutation hactive hfresh
      (physicalActiveWord_lastGap_separate_of_pairSeparated
        graph hbase row column hrow hlast permutation
        hactive hfresh hpair)

/-- The checked first east request across a gap supplies exactly the
one-pair cycle separation needed by the final-gap word update. Its
two target labels are the actual current rotation targets of the
source-paid physical site. -/
theorem graphEastFirstSignal_lastGap_firstReturnUpdate
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (i : Fin (eastJoins graph.vertexCount).length)
    (hminimal : (eastPairAt graph i).1.1 =
      (eastPairAt graph i).1.2 + 2)
    (hactive :
      let requests := graphHalfMatrixScheduleProgram.run graph
      let boundary := Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take
          ((southJoins graph.vertexCount).length + i.val))
      FirstReturnOnMarked boundary
        {point | point ∈ physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2}
        (List.formPerm (physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2)))
    (hfresh :
      let requests := graphHalfMatrixScheduleProgram.run graph
      let boundary := Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take
          ((southJoins graph.vertexCount).length + i.val))
      FirstReturnOnMarked boundary
        {point | point ∈ physicalNewColumnWord graph hbase
          (eastPairAt graph i).1.1}
        (List.formPerm (physicalNewColumnWord graph hbase
          (eastPairAt graph i).1.1))) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
      (boundaryShift requests.length)
      ((graphSignalBoundaryPacket graph).take
        ((southJoins graph.vertexCount).length + i.val))
    let row := (eastPairAt graph i).1.1
    let column := (eastPairAt graph i).1.2
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    FirstReturnOnMarked (swap east west * boundary)
      {point | point ∈ physicalActiveWord graph hbase (row + 1) 0}
      (List.formPerm (physicalActiveWord graph hbase (row + 1) 0)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let row := (eastPairAt graph i).1.1
  let column := (eastPairAt graph i).1.2
  let boundary := Undec.Core.Holant.Source.FixedDartMap.boundaryPermFold
    (boundaryShift requests.length)
    ((graphSignalBoundaryPacket graph).take
      ((southJoins graph.vertexCount).length + i.val))
  have hpair : eastPairAt graph i ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  have heast := eastJoins_second_eq_east graph.vertexCount
    (eastPairAt graph i) hpair
  have hrequest : ((row, column), (row, column + 1)) ∈
      eastJoins graph.vertexCount := by
    have hpair' : ((eastPairAt graph i).1, east (eastPairAt graph i).1) ∈
        eastJoins graph.vertexCount := by
      convert hpair using 1
      exact Prod.ext rfl heast.symm
    simpa only [row, column, east] using hpair'
  have hrow : row < graph.vertexCount :=
    ((eastJoins_mem_iff graph.vertexCount row column).mp hrequest).2
  have hnot := graphEastFirstSignal_compactDifferentCycles
    graph i hminimal
  have hlabels := eastEntryAt_targetLabels graph hbase i
  change ¬boundary.SameCycle (eastEntryAt graph i).2.1
    (eastEntryAt graph i).2.2 at hnot
  dsimp only at hlabels
  rw [hlabels.1, hlabels.2] at hnot
  exact physicalActiveWord_lastGap_firstReturnUpdate_of_pairSeparated
    graph hbase row column hrow hminimal.symm boundary hactive hfresh hnot

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
