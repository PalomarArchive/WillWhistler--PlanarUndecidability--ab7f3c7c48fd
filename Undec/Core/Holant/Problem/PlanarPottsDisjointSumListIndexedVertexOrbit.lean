module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedRotation
public import Undec.Core.Holant.Source.MapDisjointSumJoinVertexSeparation
public import Mathlib.Tactic

/-!
# Vertex orbits inside numbered disjoint-sum blocks

The list fold of maps keeps every initial vertex orbit inside its
numbered block. These results transfer exact local port separation to
the assembled forest without relying on its later joins.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem disjointSumList_sameVertex_prefix_iff
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (first second : Fin head.dartCount) :
    ((disjointSumList head tail).rotationPermutation
      (disjointSumList_wellFormed head tail hhead htail)).SameCycle
        (disjointSumListPrefixDart head tail first)
        (disjointSumListPrefixDart head tail second) ↔
      (head.rotationPermutation hhead).SameCycle first second := by
  induction tail generalizing head with
  | nil => simpa [disjointSumList, disjointSumListPrefixDart] using
      Iff.rfl
  | cons next rest ih =>
      let middle := head.disjointSum next
      have hnext : next.WellFormed := htail next (by simp)
      have hmiddle : middle.WellFormed :=
        head.disjointSum_wellFormed next hhead hnext
      have hrest : ∀ code ∈ rest, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      have hfirst : disjointSumListPrefixDart head (next :: rest) first =
          disjointSumListPrefixDart middle rest
            (finSumFinEquiv (Sum.inl first)) := Fin.ext rfl
      have hsecond : disjointSumListPrefixDart head (next :: rest) second =
          disjointSumListPrefixDart middle rest
            (finSumFinEquiv (Sum.inl second)) := Fin.ext rfl
      change ((disjointSumList middle rest).rotationPermutation
        (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
          (disjointSumListPrefixDart head (next :: rest) first)
          (disjointSumListPrefixDart head (next :: rest) second) ↔ _
      rw [hfirst, hsecond]
      exact (ih middle hmiddle hrest _ _).trans
        (head.disjointSum_sameVertex_left_iff next hhead hnext
          first second)

/-- A dart in the initial prefix cannot share a vertex with any
subsequently appended block, regardless of the sizes of intervening
blocks. -/
theorem disjointSumList_notSameVertex_prefix_block
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (frontDart : Fin head.dartCount)
    (index : Fin tail.length)
    (dart : Fin tail[index.val].dartCount) :
    ¬ ((disjointSumList head tail).rotationPermutation
      (disjointSumList_wellFormed head tail hhead htail)).SameCycle
        (disjointSumListPrefixDart head tail frontDart)
        (disjointSumListBlockDart head tail index dart) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons next rest ih =>
      let middle := head.disjointSum next
      have hnext : next.WellFormed := htail next (by simp)
      have hmiddle : middle.WellFormed :=
        head.disjointSum_wellFormed next hhead hnext
      have hrest : ∀ code ∈ rest, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      have hprefix : disjointSumListPrefixDart head (next :: rest) frontDart =
          disjointSumListPrefixDart middle rest
            (finSumFinEquiv (Sum.inl frontDart)) := Fin.ext rfl
      cases index using Fin.cases with
      | zero =>
          change Fin next.dartCount at dart
          have hblock : disjointSumListBlockDart head (next :: rest) 0 dart =
              disjointSumListPrefixDart middle rest
                (finSumFinEquiv (Sum.inr dart)) :=
            disjointSumListBlockDart_cons_zero head next rest dart
          intro hsame
          change ((disjointSumList middle rest).rotationPermutation
            (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
              (disjointSumListPrefixDart head (next :: rest) frontDart)
              (disjointSumListBlockDart head (next :: rest) 0 dart)
            at hsame
          have hmiddleSame :=
            (disjointSumList_sameVertex_prefix_iff
              middle rest hmiddle hrest
              (finSumFinEquiv (Sum.inl frontDart))
              (finSumFinEquiv (Sum.inr dart))).mp (by
                simpa only [hprefix, hblock] using hsame)
          exact head.disjointSum_not_sameVertex_left_right
            next hhead hnext frontDart dart hmiddleSame
      | succ index =>
          change Fin rest[index.val].dartCount at dart
          have hblock :
              disjointSumListBlockDart head (next :: rest)
                  index.succ dart =
                disjointSumListBlockDart middle rest index dart :=
            disjointSumListBlockDart_cons_succ head next rest index dart
          change ¬ ((disjointSumList middle rest).rotationPermutation
            (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
              (disjointSumListPrefixDart head (next :: rest) frontDart)
              (disjointSumListBlockDart head (next :: rest)
                index.succ dart)
          simpa only [hprefix, hblock] using
            ih middle hmiddle hrest
              (finSumFinEquiv (Sum.inl frontDart)) index dart

/-- Vertex orbit membership within one indexed block is exactly its
original local orbit membership. -/
theorem disjointSumList_sameVertex_block_iff
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (index : Fin tail.length)
    (first second : Fin tail[index.val].dartCount) :
    ((disjointSumList head tail).rotationPermutation
      (disjointSumList_wellFormed head tail hhead htail)).SameCycle
        (disjointSumListBlockDart head tail index first)
        (disjointSumListBlockDart head tail index second) ↔
      (tail[index.val].rotationPermutation
        (htail tail[index.val] (List.getElem_mem ..))).SameCycle
          first second := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons block rest ih =>
      let middle := head.disjointSum block
      have hblock : block.WellFormed := htail block (by simp)
      have hmiddle : middle.WellFormed :=
        head.disjointSum_wellFormed block hhead hblock
      have hrest : ∀ code ∈ rest, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      cases index using Fin.cases with
      | zero =>
          change Fin block.dartCount at first second
          have hfirst := disjointSumListBlockDart_cons_zero
            head block rest first
          have hsecond := disjointSumListBlockDart_cons_zero
            head block rest second
          change ((disjointSumList middle rest).rotationPermutation
            (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
              (disjointSumListBlockDart head (block :: rest) 0 first)
              (disjointSumListBlockDart head (block :: rest) 0 second) ↔
            (block.rotationPermutation hblock).SameCycle first second
          rw [hfirst, hsecond]
          exact (disjointSumList_sameVertex_prefix_iff
            middle rest hmiddle hrest _ _).trans
              (head.disjointSum_sameVertex_right_iff
                block hhead hblock first second)
      | succ index =>
          change Fin rest[index.val].dartCount at first second
          have hfirst := disjointSumListBlockDart_cons_succ
            head block rest index first
          have hsecond := disjointSumListBlockDart_cons_succ
            head block rest index second
          change ((disjointSumList middle rest).rotationPermutation
            (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
              (disjointSumListBlockDart head (block :: rest)
                index.succ first)
              (disjointSumListBlockDart head (block :: rest)
                index.succ second) ↔ _
          simpa [hfirst, hsecond, middle] using
            ih middle hmiddle hrest index first second

/-- Distinct indexed blocks have disjoint vertex orbits in the exact
left-folded numbered map. -/
theorem disjointSumList_notSameVertex_blocks_of_ne
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (firstIndex secondIndex : Fin tail.length)
    (hne : firstIndex ≠ secondIndex)
    (first : Fin tail[firstIndex.val].dartCount)
    (second : Fin tail[secondIndex.val].dartCount) :
    ¬ ((disjointSumList head tail).rotationPermutation
      (disjointSumList_wellFormed head tail hhead htail)).SameCycle
        (disjointSumListBlockDart head tail firstIndex first)
        (disjointSumListBlockDart head tail secondIndex second) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 firstIndex
  | cons block rest ih =>
      let middle := head.disjointSum block
      have hblock : block.WellFormed := htail block (by simp)
      have hmiddle : middle.WellFormed :=
        head.disjointSum_wellFormed block hhead hblock
      have hrest : ∀ code ∈ rest, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      cases firstIndex using Fin.cases with
      | zero =>
          cases secondIndex using Fin.cases with
          | zero => exact False.elim (hne rfl)
          | succ secondIndex =>
              change Fin block.dartCount at first
              change Fin rest[secondIndex.val].dartCount at second
              have hfirst := disjointSumListBlockDart_cons_zero
                head block rest first
              have hsecond := disjointSumListBlockDart_cons_succ
                head block rest secondIndex second
              change ¬ ((disjointSumList middle rest).rotationPermutation
                (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
                  (disjointSumListBlockDart head (block :: rest) 0 first)
                  (disjointSumListBlockDart head (block :: rest)
                    secondIndex.succ second)
              simpa [hfirst, hsecond, middle] using
                disjointSumList_notSameVertex_prefix_block
                  middle rest hmiddle hrest
                  (finSumFinEquiv (Sum.inr first)) secondIndex second
      | succ firstIndex =>
          cases secondIndex using Fin.cases with
          | zero =>
              change Fin rest[firstIndex.val].dartCount at first
              change Fin block.dartCount at second
              have hfirst := disjointSumListBlockDart_cons_succ
                head block rest firstIndex first
              have hsecond := disjointSumListBlockDart_cons_zero
                head block rest second
              change ¬ ((disjointSumList middle rest).rotationPermutation
                (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
                  (disjointSumListBlockDart head (block :: rest)
                    firstIndex.succ first)
                  (disjointSumListBlockDart head (block :: rest) 0 second)
              intro hsame
              have hreverse := disjointSumList_notSameVertex_prefix_block
                middle rest hmiddle hrest
                (finSumFinEquiv (Sum.inr second)) firstIndex first
              apply hreverse
              simpa [hfirst, hsecond, middle] using hsame.symm
          | succ secondIndex =>
              change Fin rest[firstIndex.val].dartCount at first
              change Fin rest[secondIndex.val].dartCount at second
              have hne' : firstIndex ≠ secondIndex := by
                intro heq
                exact hne (congrArg Fin.succ heq)
              have hfirst := disjointSumListBlockDart_cons_succ
                head block rest firstIndex first
              have hsecond := disjointSumListBlockDart_cons_succ
                head block rest secondIndex second
              change ¬ ((disjointSumList middle rest).rotationPermutation
                (disjointSumList_wellFormed middle rest hmiddle hrest)).SameCycle
                  (disjointSumListBlockDart head (block :: rest)
                    firstIndex.succ first)
                  (disjointSumListBlockDart head (block :: rest)
                    secondIndex.succ second)
              simpa [hfirst, hsecond, middle] using
                ih middle hmiddle hrest firstIndex secondIndex hne'
                  first second

end Undec.Core.Holant.Problem.Potts
