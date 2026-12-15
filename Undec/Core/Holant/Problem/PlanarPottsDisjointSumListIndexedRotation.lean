module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListComponents
public import Mathlib.Tactic

/-!
# Rotation inside a numbered disjoint-sum block

The list fold concatenates blocks with variable dart counts. Every
initial block retains its literal rotation at its cumulative offset.
This is a reusable table-to-typed-port bridge independent of the
particular 64/66-dart Hunt cells.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def disjointSumListPrefixDart
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    Fin (disjointSumList head tail).dartCount :=
  ⟨dart.val, by
    rw [disjointSumList_dartCount]
    have := dart.isLt
    omega⟩

theorem disjointSumList_rotation_prefix
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    (disjointSumList head tail).rotation
      (disjointSumListPrefixDart head tail dart) =
        disjointSumListPrefixDart head tail
          (head.rotation dart) := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
      let middle := head.disjointSum next
      let lifted : Fin middle.dartCount :=
        finSumFinEquiv (Sum.inl dart)
      have hpoint :
          disjointSumListPrefixDart head (next :: rest) dart =
            disjointSumListPrefixDart middle rest lifted := by
        apply Fin.ext
        rfl
      have hresult :
          disjointSumListPrefixDart head (next :: rest)
              (head.rotation dart) =
            disjointSumListPrefixDart middle rest
              (middle.rotation lifted) := by
        apply Fin.ext
        change (head.rotation dart).val = (middle.rotation lifted).val
        exact congrArg Fin.val
          (head.disjointSum_rotation_left next dart).symm
      change (disjointSumList middle rest).rotation
        (disjointSumListPrefixDart head (next :: rest) dart) =
          disjointSumListPrefixDart head (next :: rest)
            (head.rotation dart)
      rw [hpoint, hresult]
      exact ih middle lifted

/-- A local dart in the indexed tail block, shifted by all preceding
dart counts. -/
def disjointSumListBlockDart
    (head : MapCode) (tail : List MapCode)
    (index : Fin tail.length)
    (dart : Fin tail[index.val].dartCount) :
    Fin (disjointSumList head tail).dartCount :=
  ⟨head.dartCount +
      ((tail.map MapCode.dartCount).take index.val).sum + dart.val,
    by
      let lengths := tail.map MapCode.dartCount
      have hindex : index.val < lengths.length := by
        simpa [lengths] using index.isLt
      have hstep := List.sum_take_succ lengths index.val hindex
      have htotal :
          (lengths.take (index.val + 1)).sum ≤ lengths.sum := by
        calc
          _ ≤ (lengths.take (index.val + 1)).sum +
              (lengths.drop (index.val + 1)).sum :=
                Nat.le_add_right _ _
          _ = lengths.sum := by
            rw [← List.sum_append, List.take_append_drop]
      have hlocal := dart.isLt
      have hsize : lengths[index.val] = tail[index.val].dartCount := by
        simp [lengths]
      rw [disjointSumList_dartCount]
      change head.dartCount + (lengths.take index.val).sum + dart.val <
        head.dartCount + lengths.sum
      omega⟩

theorem disjointSumListBlockDart_cons_zero
    (head first : MapCode) (rest : List MapCode)
    (dart : Fin first.dartCount) :
    disjointSumListBlockDart head (first :: rest)
        (0 : Fin (first :: rest).length) dart =
      disjointSumListPrefixDart (head.disjointSum first) rest
        (finSumFinEquiv (Sum.inr dart)) := by
  apply Fin.ext
  rfl

theorem disjointSumListBlockDart_cons_succ
    (head first : MapCode) (rest : List MapCode)
    (index : Fin rest.length)
    (dart : Fin rest[index.val].dartCount) :
    disjointSumListBlockDart head (first :: rest)
        index.succ dart =
      disjointSumListBlockDart (head.disjointSum first) rest
        index dart := by
  apply Fin.ext
  simp only [disjointSumListBlockDart,
    Fin.val_succ, List.map_cons, List.take_succ_cons, List.sum_cons]
  simp only [MapCode.disjointSum]
  omega

/-- Every indexed block keeps its exact local rotation in the global
numbered disjoint sum, even when block sizes vary. -/
theorem disjointSumList_rotation_block
    (head : MapCode) (tail : List MapCode)
    (index : Fin tail.length)
    (dart : Fin tail[index.val].dartCount) :
    (disjointSumList head tail).rotation
      (disjointSumListBlockDart head tail index dart) =
        disjointSumListBlockDart head tail index
          (tail[index.val].rotation dart) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons first rest ih =>
      cases index using Fin.cases with
      | zero =>
          change Fin first.dartCount at dart
          change (disjointSumList (head.disjointSum first) rest).rotation
            (disjointSumListBlockDart head (first :: rest) 0 dart) =
              disjointSumListBlockDart head (first :: rest) 0
                (first.rotation dart)
          have hrotation := disjointSumList_rotation_prefix
            (head.disjointSum first) rest
            (finSumFinEquiv (Sum.inr dart))
          simpa only [MapCode.disjointSum_rotation_right,
            disjointSumListBlockDart_cons_zero] using hrotation
      | succ index =>
          change Fin rest[index.val].dartCount at dart
          change (disjointSumList (head.disjointSum first) rest).rotation
            (disjointSumListBlockDart head (first :: rest) index.succ dart) =
              disjointSumListBlockDart head (first :: rest) index.succ
                (rest[index.val].rotation dart)
          simpa only [disjointSumListBlockDart_cons_succ] using
            ih (head.disjointSum first) index dart

end Undec.Core.Holant.Problem.Potts
