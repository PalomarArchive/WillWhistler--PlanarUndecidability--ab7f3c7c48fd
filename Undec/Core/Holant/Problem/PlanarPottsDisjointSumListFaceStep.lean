module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumList
public import Undec.Core.Holant.Source.MapDisjointSumJoinFaceWalk

/-!
# Face steps in the head interval of a disjoint-sum list

Appending any list of maps preserves every face step in the fixed
numbered interval of the original head. This is the first transport
needed to embed each guarded crossing's short exterior walk in the
entire physical forest.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

def headDart (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    Fin (disjointSumList head tail).dartCount :=
  ⟨dart.val, by
    rw [disjointSumList_dartCount]
    omega⟩

@[simp] theorem headDart_val
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    (headDart head tail dart).val = dart.val := rfl

private theorem faceRotation_val_of_eq
    (first second : MapCode) (hcode : first = second)
    (firstDart : Fin first.dartCount)
    (secondDart : Fin second.dartCount)
    (hval : firstDart.val = secondDart.val) :
    (first.faceRotation firstDart).val =
      (second.faceRotation secondDart).val := by
  subst second
  have hdart : firstDart = secondDart := Fin.ext hval
  subst secondDart
  rfl

theorem disjointSumList_faceRotation_head
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    (disjointSumList head tail).faceRotation
      (headDart head tail dart) =
        headDart head tail (head.faceRotation dart) := by
  induction tail generalizing head with
  | nil =>
      rfl
  | cons next rest ih =>
      have hlocal :
          (head.disjointSum next).faceRotation
              (Fin.castAdd next.dartCount dart) =
            Fin.castAdd next.dartCount (head.faceRotation dart) := by
        simpa only [show Fin.castAdd next.dartCount dart =
            finSumFinEquiv (Sum.inl dart) from rfl,
          show Fin.castAdd next.dartCount (head.faceRotation dart) =
            finSumFinEquiv (Sum.inl (head.faceRotation dart)) from rfl]
          using head.disjointSum_faceRotation_left next dart
      change (disjointSumList (head.disjointSum next) rest).faceRotation
          (headDart head (next :: rest) dart) =
        headDart head (next :: rest) (head.faceRotation dart)
      have hleft : headDart head (next :: rest) dart =
          headDart (head.disjointSum next) rest
            (Fin.castAdd next.dartCount dart) := by
        apply Fin.ext
        rfl
      have hright : headDart head (next :: rest)
          (head.faceRotation dart) =
          headDart (head.disjointSum next) rest
            (Fin.castAdd next.dartCount (head.faceRotation dart)) := by
        apply Fin.ext
        rfl
      rw [hleft, ih (head.disjointSum next)
        (Fin.castAdd next.dartCount dart), hlocal, hright]

/-- A face step inside one selected list block keeps its numeric
offset, including after every later block has been appended. -/
theorem disjointSumList_faceRotation_block_val
    (head : MapCode) (tail : List MapCode)
    (index : Fin tail.length)
    (dart : Fin (tail[index.val]).dartCount)
    (global : Fin (disjointSumList head tail).dartCount)
    (hglobal : global.val =
      head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum + dart.val) :
    ((disjointSumList head tail).faceRotation global).val =
      head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum +
          ((tail[index.val]).faceRotation dart).val := by
  let before := disjointSumList head (tail.take index.val)
  let currentBlock := tail[index.val]
  let after := tail.drop (index.val + 1)
  have hsplit : disjointSumList head tail =
      disjointSumList (before.disjointSum currentBlock) after := by
    have htail : tail = tail.take index.val ++
        currentBlock :: after := by
      calc
        tail = tail.take index.val ++ tail.drop index.val :=
          (List.take_append_drop index.val tail).symm
        _ = tail.take index.val ++ currentBlock :: after := by
          rw [List.drop_eq_getElem_cons index.isLt]
    rw [htail]
    simp only [disjointSumList, List.foldl_append, List.foldl_cons]
    rfl
  have hbeforeCount : before.dartCount =
      head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum :=
    disjointSumList_dartCount head (tail.take index.val)
  let localDart : Fin (before.disjointSum currentBlock).dartCount :=
    Fin.natAdd before.dartCount dart
  let lifted : Fin
      (disjointSumList (before.disjointSum currentBlock) after).dartCount :=
    headDart (before.disjointSum currentBlock) after localDart
  have hlocal :
      (before.disjointSum currentBlock).faceRotation localDart =
        Fin.natAdd before.dartCount (currentBlock.faceRotation dart) := by
    simpa only [localDart, currentBlock,
      show Fin.natAdd before.dartCount dart =
          finSumFinEquiv (Sum.inr dart) from rfl,
      show Fin.natAdd before.dartCount (currentBlock.faceRotation dart) =
          finSumFinEquiv (Sum.inr (currentBlock.faceRotation dart)) from rfl]
      using before.disjointSum_faceRotation_right currentBlock dart
  have hlift :
      (disjointSumList (before.disjointSum currentBlock) after).faceRotation
        lifted =
          headDart (before.disjointSum currentBlock) after
            (Fin.natAdd before.dartCount
              (currentBlock.faceRotation dart)) := by
    rw [disjointSumList_faceRotation_head, hlocal]
  have hglobalLift :
      Fin.cast (congrArg MapCode.dartCount hsplit) global = lifted := by
    apply Fin.ext
    change global.val = before.dartCount + dart.val
    rw [hglobal, hbeforeCount]
  have hvalue := congrArg Fin.val hlift
  have htransport := faceRotation_val_of_eq
    (disjointSumList head tail)
    (disjointSumList (before.disjointSum currentBlock) after)
    hsplit global lifted (by
      have h := congrArg Fin.val hglobalLift
      simpa only [Fin.val_cast] using h)
  calc
    _ = ((disjointSumList (before.disjointSum currentBlock) after).faceRotation
        lifted).val := htransport
    _ = before.dartCount +
          ((tail[index.val]).faceRotation dart).val := by
      exact hvalue.trans (by rfl)
    _ = head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum +
          ((tail[index.val]).faceRotation dart).val := by
      rw [hbeforeCount]

end Undec.Core.Holant.Problem.Potts
