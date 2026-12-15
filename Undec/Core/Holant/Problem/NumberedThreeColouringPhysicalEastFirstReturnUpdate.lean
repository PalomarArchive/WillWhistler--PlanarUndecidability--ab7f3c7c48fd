module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalEastReturnWord
public import Undec.Core.Holant.Source.PermutationMarkedDoubleErasure
public import Undec.Core.Holant.Source.PermutationMarkedUnionSeparated

/-!
# Exact physical first-return update at a repeated east gap

If the current compact boundary presents the physical active word,
joining its east and west targets and forgetting those two consumed
targets presents the next active word. The theorem retains the exact
face-output swap on the ambient boundary permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringEastActiveWord

theorem physicalActiveWord_sameGap_firstReturnUpdate
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row column : ℕ)
    (hrow : row < graph.vertexCount)
    (hgap : column + 2 < row)
    (permutation : Equiv.Perm (SouthBoundary graph))
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ physicalActiveWord graph hbase row column}
      (List.formPerm (physicalActiveWord graph hbase row column))) :
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    FirstReturnOnMarked (swap east west * permutation)
      {point | point ∈ physicalActiveWord graph hbase row (column + 1)}
      (List.formPerm (physicalActiveWord graph hbase row (column + 1))) := by
  let east := targetBoundary graph hbase (.east row column)
  let west := targetBoundary graph hbase (.west row (column + 1))
  let oldWord := physicalActiveWord graph hbase row column
  let newWord := physicalActiveWord graph hbase row (column + 1)
  let middle := (sourceRemainder graph.vertexCount row column ++
    lowerTail graph.vertexCount row column ++
    higherTail graph.vertexCount row (column + 1)).map
      (targetBoundary graph hbase)
  let nextBlock := (partialColumn graph.vertexCount row (column + 1)).map
    (targetBoundary graph hbase)
  have hwords := physicalActiveWord_sameGap_splice
    graph hbase row column hrow hgap
  have hold : oldWord = east :: middle ++ nextBlock ++ [west] := by
    simpa [oldWord, east, west, middle, nextBlock] using hwords.1
  have hnext : newWord = nextBlock ++ middle := by
    simpa [newWord, middle, nextBlock] using hwords.2
  have heast : east ∈ oldWord := by
    rw [hold]
    simp
  have hwest : west ∈ oldWord := by
    rw [hold]
    simp
  have hnodup : oldWord.Nodup :=
    physicalActiveWord_nodup graph hbase row column (by omega)
  have hdistinct : east ≠ west := by
    rw [hold] at hnodup
    intro heq
    have hnot := (List.nodup_cons.mp hnodup).1
    apply hnot
    simp [heq]
  have hset : (({point | point ∈ oldWord} \ {west}) \ {east}) =
      {point | point ∈ newWord} := by
    have hnodup' : (east :: middle ++ nextBlock ++ [west]).Nodup := by
      simpa [hold] using hnodup
    have heastNot : east ∉ middle ++ nextBlock := by
      intro hmem
      have htail : east ∈ middle ++ nextBlock ++ [west] :=
        List.mem_append.mpr (Or.inl hmem)
      exact (List.nodup_cons.mp hnodup').1 htail
    have hwestNot : west ∉ middle ++ nextBlock := by
      have hfull : ((east :: middle ++ nextBlock) ++ [west]).Nodup := by
        simpa [List.cons_append, List.append_assoc] using hnodup'
      intro hmem
      have hfront : west ∈ east :: middle ++ nextBlock :=
        List.mem_cons_of_mem _ hmem
      exact (List.disjoint_of_nodup_append hfull)
        hfront (by simp)
    ext point
    rw [hold, hnext]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, List.mem_cons,
      List.mem_append]
    have hnotEast : point ∈ middle ∨ point ∈ nextBlock →
        point ≠ east := by
      intro hmem heq
      subst point
      exact heastNot (List.mem_append.mpr hmem)
    have hnotWest : point ∈ middle ∨ point ∈ nextBlock →
        point ≠ west := by
      intro hmem heq
      subst point
      exact hwestNot (List.mem_append.mpr hmem)
    tauto
  have hupdated := hreturn.swap_erase_two permutation
    (List.formPerm oldWord) {point | point ∈ oldWord}
    east west heast hwest hdistinct
  have hperm := physicalActiveWord_sameGap_returnUpdate
    graph hbase row column hrow hgap
  dsimp only at hperm
  rw [hset, hperm] at hupdated
  exact hupdated

/-- A final gap merges the current active face with a separate fresh
column face. The hypothesis states the exact required cycle
separation in the compact boundary permutation; the source-paid
cross-component theorem will discharge it at minimal-row joins. -/
theorem physicalActiveWord_lastGap_firstReturnUpdate_of_separate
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
    (hseparate : ∀ first ∈ physicalActiveWord graph hbase row column,
      ∀ second ∈ physicalNewColumnWord graph hbase row,
        ¬permutation.SameCycle first second) :
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    FirstReturnOnMarked (swap east west * permutation)
      {point | point ∈ physicalActiveWord graph hbase (row + 1) 0}
      (List.formPerm (physicalActiveWord graph hbase (row + 1) 0)) := by
  let east := targetBoundary graph hbase (.east row column)
  let west := targetBoundary graph hbase (.west row (column + 1))
  let oldWord := physicalActiveWord graph hbase row column
  let freshWord := physicalNewColumnWord graph hbase row
  let newWord := physicalActiveWord graph hbase (row + 1) 0
  let descending := (descendingColumns graph.vertexCount (row + 1) 1 column).map
    (targetBoundary graph hbase)
  let eastTail := (eastRun graph.vertexCount (row + 1) 0).map
    (targetBoundary graph hbase)
  let freshTail := (fullColumn graph.vertexCount (row + 1) (column + 1)).map
    (targetBoundary graph hbase)
  have hwords := activeWord_lastGap_merge
    graph.vertexCount row column hrow hlast
  have hold : oldWord = east :: descending ++ eastTail := by
    simpa [oldWord, east, descending, eastTail,
      physicalActiveWord, List.map_append] using
      congrArg (List.map (targetBoundary graph hbase)) hwords.1
  have hfreshWord : freshWord = freshTail ++ [west] := by
    simpa [freshWord, west, freshTail,
      physicalNewColumnWord, List.map_append] using
      congrArg (List.map (targetBoundary graph hbase)) hwords.2.1
  have hnew : newWord = eastTail ++ freshTail ++ descending := by
    simpa [newWord, eastTail, freshTail, descending,
      physicalActiveWord, List.map_append, List.append_assoc] using
      congrArg (List.map (targetBoundary graph hbase)) hwords.2.2
  have hcombined : (oldWord ++ (west :: freshTail)).Nodup := by
    have h := physicalLastGap_combined_nodup graph hbase
      row column hrow hlast
    simpa [hold, descending, eastTail, freshTail,
      List.map_append, List.append_assoc] using h
  have hdisjoint : ∀ first ∈ oldWord, ∀ second ∈ freshWord,
      first ≠ second := by
    intro first hfirst second hsecond
    have hsecond' : second ∈ west :: freshTail := by
      rw [hfreshWord] at hsecond
      rcases List.mem_append.mp hsecond with htail | hlast
      · exact List.mem_cons_of_mem west htail
      · have heq : second = west := by simpa using hlast
        subst second
        exact List.mem_cons_self
    intro heq
    subst second
    exact (List.disjoint_of_nodup_append hcombined) hfirst hsecond'
  have hrightClosed : ∀ point ∈ {point | point ∈ freshWord},
      List.formPerm freshWord point ∈ {point | point ∈ freshWord} := by
    intro point hpoint
    exact List.formPerm_apply_mem_of_mem hpoint
  have hrightFixLeft : ∀ point ∈ {point | point ∈ oldWord},
      List.formPerm freshWord point = point := by
    intro point hpoint
    apply List.formPerm_apply_of_notMem
    intro hmem
    exact hdisjoint point hpoint point hmem rfl
  have hleftFixRight : ∀ point ∈ {point | point ∈ freshWord},
      List.formPerm oldWord point = point := by
    intro point hpoint
    apply List.formPerm_apply_of_notMem
    intro hmem
    exact hdisjoint point hmem point hpoint rfl
  have hunion := FirstReturnOnMarked.union_of_separateCycles
    permutation (List.formPerm oldWord) (List.formPerm freshWord)
    {point | point ∈ oldWord} {point | point ∈ freshWord}
    hseparate hrightClosed hrightFixLeft hleftFixRight hactive hfresh
  have heast : east ∈ oldWord := by rw [hold]; simp
  have hwest : west ∈ freshWord := by rw [hfreshWord]; simp
  have hwestUnion : west ∈
      ({point | point ∈ oldWord} ∪ {point | point ∈ freshWord}) :=
    Or.inr hwest
  have heastUnion : east ∈
      ({point | point ∈ oldWord} ∪ {point | point ∈ freshWord}) :=
    Or.inl heast
  have hdistinct : east ≠ west :=
    hdisjoint east heast west hwest
  have hupdated := hunion.swap_erase_two_reverse permutation
    (List.formPerm oldWord * List.formPerm freshWord)
    ({point | point ∈ oldWord} ∪ {point | point ∈ freshWord})
    east west heastUnion hwestUnion hdistinct
  have hset : ((({point | point ∈ oldWord} ∪
      {point | point ∈ freshWord}) \ {east}) \ {west}) =
        {point | point ∈ newWord} := by
    ext point
    rw [hold, hfreshWord, hnew]
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, List.mem_cons, List.mem_append]
    have hrestNodup := hcombined
    rw [hold] at hrestNodup
    have heastNot : east ∉ descending ++ eastTail ++ freshTail := by
      intro hmem
      have hfull : (east :: descending ++ eastTail ++
          (west :: freshTail)).Nodup := by
        simpa [List.append_assoc] using hrestNodup
      have htail : east ∈ descending ++ eastTail ++
          (west :: freshTail) := by
        rcases List.mem_append.mp hmem with hleft | hright
        · exact List.mem_append.mpr (Or.inl hleft)
        · exact List.mem_append.mpr
            (Or.inr (List.mem_cons_of_mem west hright))
      exact (List.nodup_cons.mp hfull).1 htail
    have hwestNot : west ∉ descending ++ eastTail ++ freshTail := by
      intro hmem
      have hfull : ((east :: descending ++ eastTail) ++
          (west :: freshTail)).Nodup := by
        simpa [hold] using hcombined
      rcases List.mem_append.mp hmem with hleft | hright
      · exact (List.disjoint_of_nodup_append hfull)
          (List.mem_cons_of_mem east hleft) (by simp)
      · have hfreshNodup : (west :: freshTail).Nodup :=
          List.Nodup.of_append_right hfull
        exact (List.nodup_cons.mp hfreshNodup).1 hright
    have hnotEast : (point ∈ descending ∨ point ∈ eastTail ∨
        point ∈ freshTail) → point ≠ east := by
      intro hmem heq
      subst point
      exact heastNot (by simpa [List.mem_append] using hmem)
    have hnotWest : (point ∈ descending ∨ point ∈ eastTail ∨
        point ∈ freshTail) → point ≠ west := by
      intro hmem heq
      subst point
      exact hwestNot (by simpa [List.mem_append] using hmem)
    tauto
  have hperm := physicalActiveWord_lastGap_returnUpdate
    graph hbase row column hrow hlast
  dsimp only at hperm
  rw [hset, hperm] at hupdated
  exact hupdated

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
