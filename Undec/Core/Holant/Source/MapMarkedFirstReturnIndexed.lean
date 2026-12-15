module

public import Undec.Core.Holant.Source.MapMarkedFirstReturnForest
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedRotation

/-!
# Indexed marked returns in a numbered forest

The marked-return certificate on a disjoint forest can be read at a
particular original component. This includes variable component sizes;
the embedding is exactly the block embedding of the map-code fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MarkedFirstReturnMap

open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source.Permutation

/-- The original head dart retains its numeric value in the fold. -/
def prefixDart
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (dart : Fin head.code.dartCount) :
    Fin (disjointSumList head tail).code.dartCount :=
  ⟨dart.val, by
    rw [disjointSumList_code]
    change dart.val < (Problem.Potts.disjointSumList head.code
      (tail.map code)).dartCount
    rw [disjointSumList_dartCount]
    have := dart.isLt
    omega⟩

/-- A component dart, shifted by the exact sum of preceding sizes. -/
def blockDart
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (index : Fin tail.length)
    (dart : Fin tail[index.val].code.dartCount) :
    Fin (disjointSumList head tail).code.dartCount :=
  ⟨head.code.dartCount +
      ((tail.map fun item => item.code.dartCount).take index.val).sum + dart.val,
    by
      let lengths := tail.map fun item => item.code.dartCount
      have hindex : index.val < lengths.length := by
        simpa [lengths] using index.isLt
      have hstep := List.sum_take_succ lengths index.val hindex
      have htotal : (lengths.take (index.val + 1)).sum ≤ lengths.sum := by
        calc
          _ ≤ (lengths.take (index.val + 1)).sum +
              (lengths.drop (index.val + 1)).sum := Nat.le_add_right _ _
          _ = lengths.sum := by
            rw [← List.sum_append, List.take_append_drop]
      have hlocal := dart.isLt
      have hsize : lengths[index.val] = tail[index.val].code.dartCount := by
        simp [lengths]
      rw [disjointSumList_code]
      change head.code.dartCount + (lengths.take index.val).sum +
        dart.val < (Problem.Potts.disjointSumList head.code
          (tail.map code)).dartCount
      rw [disjointSumList_dartCount]
      simp only [List.map_map, Function.comp_def]
      change head.code.dartCount + (lengths.take index.val).sum +
        dart.val < head.code.dartCount + lengths.sum
      omega⟩

theorem blockDart_cons_zero
    (head first : MarkedFirstReturnMap)
    (rest : List MarkedFirstReturnMap)
    (dart : Fin first.code.dartCount) :
    blockDart head (first :: rest)
        (0 : Fin (first :: rest).length) dart =
      prefixDart (head.disjointSum first) rest
        (finSumFinEquiv (Sum.inr dart)) := by
  apply Fin.ext
  rfl

theorem blockDart_cons_succ
    (head first : MarkedFirstReturnMap)
    (rest : List MarkedFirstReturnMap)
    (index : Fin rest.length)
    (dart : Fin rest[index.val].code.dartCount) :
    blockDart head (first :: rest) index.succ dart =
      blockDart (head.disjointSum first) rest index dart := by
  apply Fin.ext
  simp only [blockDart, Fin.val_succ, List.map_cons,
    List.take_succ_cons, List.sum_cons]
  simp only [MarkedFirstReturnMap.disjointSum, MapCode.disjointSum]
  omega

private theorem disjointSum_marked_left
    (left right : MarkedFirstReturnMap)
    (dart : Fin left.code.dartCount)
    (hmarked : dart ∈ left.marked) :
    finSumFinEquiv (Sum.inl dart) ∈ (left.disjointSum right).marked := by
  change finSumFinEquiv (Sum.inl dart) ∈
    (MapCode.disjointSumDartEquiv left.code right.code) ''
      sumMarked left.marked right.marked
  exact ⟨Sum.inl dart, hmarked, rfl⟩

private theorem disjointSum_marked_right
    (left right : MarkedFirstReturnMap)
    (dart : Fin right.code.dartCount)
    (hmarked : dart ∈ right.marked) :
    finSumFinEquiv (Sum.inr dart) ∈ (left.disjointSum right).marked := by
  change finSumFinEquiv (Sum.inr dart) ∈
    (MapCode.disjointSumDartEquiv left.code right.code) ''
      sumMarked left.marked right.marked
  exact ⟨Sum.inr dart, hmarked, rfl⟩

private theorem disjointSum_next_left
    (left right : MarkedFirstReturnMap)
    (dart : Fin left.code.dartCount) :
    (left.disjointSum right).next (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.next dart)) := by
  exact transportPerm_apply
    (MapCode.disjointSumDartEquiv left.code right.code)
    (Equiv.Perm.sumCongr left.next right.next) (Sum.inl dart)

private theorem disjointSum_next_right
    (left right : MarkedFirstReturnMap)
    (dart : Fin right.code.dartCount) :
    (left.disjointSum right).next (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.next dart)) := by
  exact transportPerm_apply
    (MapCode.disjointSumDartEquiv left.code right.code)
    (Equiv.Perm.sumCongr left.next right.next) (Sum.inr dart)

theorem disjointSumList_prefix_marked
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (dart : Fin head.code.dartCount)
    (hmarked : dart ∈ head.marked) :
    prefixDart head tail dart ∈
      (disjointSumList head tail).marked := by
  induction tail generalizing head with
  | nil =>
      have hpoint : prefixDart head [] dart = dart := Fin.ext rfl
      change prefixDart head [] dart ∈ head.marked
      rw [hpoint]
      exact hmarked
  | cons next rest ih =>
      have hmiddle := disjointSum_marked_left head next dart hmarked
      have hresult := ih (head.disjointSum next)
        (finSumFinEquiv (Sum.inl dart)) hmiddle
      change prefixDart (head.disjointSum next) rest
          (finSumFinEquiv (Sum.inl dart)) ∈
        (disjointSumList (head.disjointSum next) rest).marked
      exact hresult

theorem disjointSumList_prefix_next
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (dart : Fin head.code.dartCount) :
    (disjointSumList head tail).next
        (prefixDart head tail dart) =
      prefixDart head tail
        (head.next dart) := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
      have hresult := ih (head.disjointSum next)
        (finSumFinEquiv (Sum.inl dart))
      have hlocal := disjointSum_next_left head next dart
      rw [hlocal] at hresult
      change (disjointSumList (head.disjointSum next) rest).next
        (prefixDart (head.disjointSum next) rest
          (finSumFinEquiv (Sum.inl dart))) =
        prefixDart (head.disjointSum next) rest
          (finSumFinEquiv (Sum.inl (head.next dart)))
      exact hresult

theorem disjointSumList_block_marked
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (index : Fin tail.length)
    (dart : Fin (tail[index.val].code.dartCount))
    (hmarked : dart ∈ (tail[index.val]).marked) :
    blockDart head tail index dart ∈
        (disjointSumList head tail).marked := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons first rest ih =>
      cases index using Fin.cases with
      | zero =>
          change Fin first.code.dartCount at dart
          change dart ∈ first.marked at hmarked
          have hfirst := disjointSum_marked_right head first dart hmarked
          have hresult := disjointSumList_prefix_marked
            (head.disjointSum first) rest
            (finSumFinEquiv (Sum.inr dart)) hfirst
          change blockDart head (first :: rest) 0 dart ∈
            (disjointSumList (head.disjointSum first) rest).marked
          rw [blockDart_cons_zero]
          exact hresult
      | succ index =>
          have hresult := ih (head.disjointSum first) index dart hmarked
          change blockDart head (first :: rest) index.succ dart ∈
            (disjointSumList (head.disjointSum first) rest).marked
          rw [blockDart_cons_succ]
          exact hresult

theorem disjointSumList_block_next
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (index : Fin tail.length)
    (dart : Fin (tail[index.val].code.dartCount)) :
    (disjointSumList head tail).next
      (blockDart head tail index dart) =
      blockDart head tail index
        ((tail[index.val]).next dart) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons first rest ih =>
      cases index using Fin.cases with
      | zero =>
          change Fin first.code.dartCount at dart
          have hresult := disjointSumList_prefix_next
            (head.disjointSum first) rest
            (finSumFinEquiv (Sum.inr dart))
          have hlocal := disjointSum_next_right head first dart
          rw [hlocal] at hresult
          change (disjointSumList (head.disjointSum first) rest).next
              (blockDart head (first :: rest) 0 dart) =
            blockDart head (first :: rest) 0 (first.next dart)
          rw [blockDart_cons_zero, blockDart_cons_zero]
          exact hresult
      | succ index =>
          have hresult := ih (head.disjointSum first) index dart
          change (disjointSumList (head.disjointSum first) rest).next
              (blockDart head (first :: rest) index.succ dart) =
            blockDart head (first :: rest) index.succ
              (rest[index.val].next dart)
          rw [blockDart_cons_succ, blockDart_cons_succ]
          exact hresult

end Undec.Core.Holant.Source.MarkedFirstReturnMap
