module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListFaceStep

/-!
# Rotation targets inside disjoint-sum blocks

The same fixed-interval argument used for face successors also
transports vertex-rotation targets. This identifies the source-paid
signal corners with positions on the compact exterior boundary.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

private theorem rotation_val_of_eq
    (first second : MapCode) (hcode : first = second)
    (firstDart : Fin first.dartCount)
    (secondDart : Fin second.dartCount)
    (hval : firstDart.val = secondDart.val) :
    (first.rotation firstDart).val =
      (second.rotation secondDart).val := by
  subst second
  have hdart : firstDart = secondDart := Fin.ext hval
  subst secondDart
  rfl

theorem disjointSumList_rotation_head
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    (disjointSumList head tail).rotation
      (headDart head tail dart) =
        headDart head tail (head.rotation dart) := by
  induction tail generalizing head with
  | nil =>
      rfl
  | cons next rest ih =>
      have hlocal :
          (head.disjointSum next).rotation
              (Fin.castAdd next.dartCount dart) =
            Fin.castAdd next.dartCount (head.rotation dart) := by
        simpa only [show Fin.castAdd next.dartCount dart =
            finSumFinEquiv (Sum.inl dart) from rfl,
          show Fin.castAdd next.dartCount (head.rotation dart) =
            finSumFinEquiv (Sum.inl (head.rotation dart)) from rfl]
          using head.disjointSum_rotation_left next dart
      change (disjointSumList (head.disjointSum next) rest).rotation
          (headDart head (next :: rest) dart) =
        headDart head (next :: rest) (head.rotation dart)
      have hleft : headDart head (next :: rest) dart =
          headDart (head.disjointSum next) rest
            (Fin.castAdd next.dartCount dart) := by
        apply Fin.ext
        rfl
      have hright : headDart head (next :: rest)
          (head.rotation dart) =
          headDart (head.disjointSum next) rest
            (Fin.castAdd next.dartCount (head.rotation dart)) := by
        apply Fin.ext
        rfl
      rw [hleft, ih (head.disjointSum next)
        (Fin.castAdd next.dartCount dart), hlocal, hright]

/-- A face step inside one selected list block keeps its numeric
offset, including after every later block has been appended. -/
theorem disjointSumList_rotation_block_val
    (head : MapCode) (tail : List MapCode)
    (index : Fin tail.length)
    (dart : Fin (tail[index.val]).dartCount)
    (global : Fin (disjointSumList head tail).dartCount)
    (hglobal : global.val =
      head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum + dart.val) :
    ((disjointSumList head tail).rotation global).val =
      head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum +
          ((tail[index.val]).rotation dart).val := by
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
      (before.disjointSum currentBlock).rotation localDart =
        Fin.natAdd before.dartCount (currentBlock.rotation dart) := by
    simpa only [localDart, currentBlock,
      show Fin.natAdd before.dartCount dart =
          finSumFinEquiv (Sum.inr dart) from rfl,
      show Fin.natAdd before.dartCount (currentBlock.rotation dart) =
          finSumFinEquiv (Sum.inr (currentBlock.rotation dart)) from rfl]
      using before.disjointSum_rotation_right currentBlock dart
  have hlift :
      (disjointSumList (before.disjointSum currentBlock) after).rotation
        lifted =
          headDart (before.disjointSum currentBlock) after
            (Fin.natAdd before.dartCount
              (currentBlock.rotation dart)) := by
    rw [disjointSumList_rotation_head, hlocal]
  have hglobalLift :
      Fin.cast (congrArg MapCode.dartCount hsplit) global = lifted := by
    apply Fin.ext
    change global.val = before.dartCount + dart.val
    rw [hglobal, hbeforeCount]
  have hvalue := congrArg Fin.val hlift
  have htransport := rotation_val_of_eq
    (disjointSumList head tail)
    (disjointSumList (before.disjointSum currentBlock) after)
    hsplit global lifted (by
      have h := congrArg Fin.val hglobalLift
      simpa only [Fin.val_cast] using h)
  calc
    _ = ((disjointSumList (before.disjointSum currentBlock) after).rotation
        lifted).val := htransport
    _ = before.dartCount +
          ((tail[index.val]).rotation dart).val := by
      exact hvalue.trans (by rfl)
    _ = head.dartCount +
        ((tail.take index.val).map MapCode.dartCount).sum +
          ((tail[index.val]).rotation dart).val := by
      rw [hbeforeCount]

end Undec.Core.Holant.Problem.Potts
