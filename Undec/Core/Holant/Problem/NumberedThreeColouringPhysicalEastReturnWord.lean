module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthTargetEmbedding
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastReturnWord

/-!
# Exact repeated-gap update on physical boundary labels

The symbolic active word is embedded into the unique 740-dart block
for each target cell. Its repeated-gap splice and marked-return
update remain exact on the compact physical boundary carrier.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringEastActiveWord

noncomputable def physicalActiveWord
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ) : List (SouthBoundary graph) :=
  (activeWord graph.vertexCount row column).map
    (targetBoundary graph hbase)

noncomputable def physicalNewColumnWord
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row : ℕ) : List (SouthBoundary graph) :=
  (newColumnWord graph.vertexCount row).map
    (targetBoundary graph hbase)

theorem physicalActiveWord_sameGap_splice
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hgap : column + 2 < row) :
    let middle := (sourceRemainder graph.vertexCount row column ++
      lowerTail graph.vertexCount row column ++
      higherTail graph.vertexCount row (column + 1)).map
        (targetBoundary graph hbase)
    let nextBlock := (partialColumn graph.vertexCount row (column + 1)).map
      (targetBoundary graph hbase)
    physicalActiveWord graph hbase row column =
      [targetBoundary graph hbase (.east row column)] ++
        middle ++ nextBlock ++
          [targetBoundary graph hbase (.west row (column + 1))] ∧
    physicalActiveWord graph hbase row (column + 1) =
      nextBlock ++ middle := by
  have hword := activeWord_sameGap_splice
    graph.vertexCount row column hrow hgap
  constructor
  · simpa [physicalActiveWord, List.map_append,
      List.append_assoc] using
        congrArg (List.map (targetBoundary graph hbase)) hword.1
  · simpa [physicalActiveWord, List.map_append,
      List.append_assoc] using
        congrArg (List.map (targetBoundary graph hbase)) hword.2

theorem physicalActiveWord_sameGap_returnUpdate
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hgap : column + 2 < row) :
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    let old := List.formPerm (physicalActiveWord graph hbase row column)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) west) east =
      List.formPerm
        (physicalActiveWord graph hbase row (column + 1)) := by
  have hword := physicalActiveWord_sameGap_splice
    graph hbase row column hrow hgap
  dsimp only at hword ⊢
  let middle := (sourceRemainder graph.vertexCount row column ++
    lowerTail graph.vertexCount row column ++
    higherTail graph.vertexCount row (column + 1)).map
      (targetBoundary graph hbase)
  let nextBlock := (partialColumn graph.vertexCount row (column + 1)).map
    (targetBoundary graph hbase)
  have hold : physicalActiveWord graph hbase row column =
      [targetBoundary graph hbase (.east row column)] ++ middle ++
        nextBlock ++
          [targetBoundary graph hbase (.west row (column + 1))] :=
    hword.1
  have hnext : physicalActiveWord graph hbase row (column + 1) =
      nextBlock ++ middle := hword.2
  have hnodup := physicalActiveWord_nodup graph hbase row column
    (by omega)
  change (physicalActiveWord graph hbase row column).Nodup at hnodup
  rw [hold] at hnodup
  rw [hold, hnext]
  simpa only [List.singleton_append] using
    repeatedGap_swap_erase_word
      (targetBoundary graph hbase (.east row column))
      (targetBoundary graph hbase (.west row (column + 1)))
      middle nextBlock hnodup

theorem physicalLastGap_combined_nodup
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hlast : column + 2 = row) :
    ((Target.east row column ::
      (descendingColumns graph.vertexCount (row + 1) 1 column ++
        eastRun graph.vertexCount (row + 1) 0) ++
        (Target.west row (column + 1) ::
          fullColumn graph.vertexCount (row + 1) (column + 1))).map
      (targetBoundary graph hbase)).Nodup := by
  let combined := Target.east row column ::
    (descendingColumns graph.vertexCount (row + 1) 1 column ++
      eastRun graph.vertexCount (row + 1) 0) ++
      (Target.west row (column + 1) ::
        fullColumn graph.vertexCount (row + 1) (column + 1))
  have hvalid : ∀ target ∈ combined, validTarget graph target := by
    intro target htarget
    change target ∈ Target.east row column ::
      (descendingColumns graph.vertexCount (row + 1) 1 column ++
        eastRun graph.vertexCount (row + 1) 0) ++
        (Target.west row (column + 1) ::
          fullColumn graph.vertexCount (row + 1) (column + 1)) at htarget
    rcases List.mem_cons.mp htarget with heast | hrest
    · subst target
      exact ⟨by omega, hrow⟩
    rcases List.mem_append.mp hrest with hleft | hright
    · rcases List.mem_append.mp hleft with hdesc | heast
      · exact descendingColumns_validTarget graph (row + 1) 1 column
          (by omega) target hdesc
      · exact eastRun_validTarget graph (row + 1) 0
          (by omega) target heast
    · rcases List.mem_cons.mp hright with hwest | hfresh
      · subst target
        exact ⟨by omega, hrow⟩
      · exact fullColumn_validTarget graph (row + 1) (column + 1)
          (by omega) target hfresh
  apply List.Nodup.map_on
  · intro first hfirst second hsecond heq
    exact targetBoundary_injOn_valid graph hbase first second
      (hvalid first hfirst) (hvalid second hsecond) heq
  · exact lastGap_combined_nodup graph.vertexCount row column hrow hlast

/-- The final east gap joins the active physical cycle to a fresh
column cycle and erases the two consumed targets. The result is the
next row's physical active word. -/
theorem physicalActiveWord_lastGap_returnUpdate
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hlast : column + 2 = row) :
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    let old := List.formPerm (physicalActiveWord graph hbase row column) *
      List.formPerm (physicalNewColumnWord graph hbase row)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) east) west =
      List.formPerm (physicalActiveWord graph hbase (row + 1) 0) := by
  let oldTail := (descendingColumns graph.vertexCount (row + 1) 1 column ++
    eastRun graph.vertexCount (row + 1) 0).map
      (targetBoundary graph hbase)
  let freshTail := (fullColumn graph.vertexCount (row + 1) (column + 1)).map
    (targetBoundary graph hbase)
  have hwords := activeWord_lastGap_merge
    graph.vertexCount row column hrow hlast
  have hold : physicalActiveWord graph hbase row column =
      targetBoundary graph hbase (.east row column) :: oldTail := by
    simpa [physicalActiveWord, oldTail, List.map_append] using
      congrArg (List.map (targetBoundary graph hbase)) hwords.1
  have hfresh : physicalNewColumnWord graph hbase row =
      freshTail ++ [targetBoundary graph hbase (.west row (column + 1))] := by
    simpa [physicalNewColumnWord, freshTail, List.map_append] using
      congrArg (List.map (targetBoundary graph hbase)) hwords.2.1
  have hnext : physicalActiveWord graph hbase (row + 1) 0 =
      (eastRun graph.vertexCount (row + 1) 0).map
        (targetBoundary graph hbase) ++ freshTail ++
        (descendingColumns graph.vertexCount (row + 1) 1 column).map
          (targetBoundary graph hbase) := by
    simpa [physicalActiveWord, freshTail, List.map_append,
      List.append_assoc] using
        congrArg (List.map (targetBoundary graph hbase)) hwords.2.2
  have hnodup := physicalLastGap_combined_nodup graph hbase
    row column hrow hlast
  have hmerged : ((targetBoundary graph hbase (.east row column) :: oldTail) ++
      (targetBoundary graph hbase (.west row (column + 1)) :: freshTail)).Nodup := by
    simpa [oldTail, freshTail, List.map_append,
      List.append_assoc] using hnodup
  have hfreshNodup :
      (targetBoundary graph hbase (.west row (column + 1)) :: freshTail).Nodup :=
    List.Nodup.of_append_right hmerged
  have hfreshRotate :
      List.formPerm
          (freshTail ++ [targetBoundary graph hbase (.west row (column + 1))]) =
        List.formPerm
          (targetBoundary graph hbase (.west row (column + 1)) :: freshTail) := by
    apply List.formPerm_eq_of_isRotated
      ((List.nodup_append_comm).mpr hfreshNodup)
    exact List.isRotated_append
  have hrestNodup : (freshTail ++ oldTail).Nodup := by
    have hwithoutEast := (List.nodup_cons.mp hnodup).2
    have hrot :
        ((targetBoundary graph hbase (.west row (column + 1)) :: freshTail) ++
          oldTail).Nodup := by
      apply (List.nodup_append_comm).mp
      simpa [oldTail, freshTail, List.map_append,
        List.append_assoc] using hwithoutEast
    exact (List.nodup_cons.mp hrot).2
  dsimp only
  rw [hold, hfresh, hfreshRotate]
  have hmerge := merge_swap_erase_heads
    (targetBoundary graph hbase (.east row column))
    (targetBoundary graph hbase (.west row (column + 1)))
    oldTail freshTail hmerged
  dsimp only at hmerge
  rw [hmerge, hnext]
  have hrotate : (freshTail ++ oldTail) ~r
      (eastRun graph.vertexCount (row + 1) 0).map
        (targetBoundary graph hbase) ++ freshTail ++
        (descendingColumns graph.vertexCount (row + 1) 1 column).map
          (targetBoundary graph hbase) := by
    simpa [oldTail, List.map_append, List.append_assoc] using
      (List.isRotated_append
        (l := freshTail ++
          (descendingColumns graph.vertexCount (row + 1) 1 column).map
            (targetBoundary graph hbase))
        (l' := (eastRun graph.vertexCount (row + 1) 0).map
          (targetBoundary graph hbase)))
  exact List.formPerm_eq_of_isRotated hrestNodup hrotate

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
