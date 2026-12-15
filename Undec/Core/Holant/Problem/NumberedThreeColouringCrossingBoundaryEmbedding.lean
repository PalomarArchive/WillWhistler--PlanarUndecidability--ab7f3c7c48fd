module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListFaceStep
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListRotation
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverGuards

/-!
# Initial exterior boundary embedding for physical crossing blocks

Each guarded crossing has a proved 24-dart exterior face cycle. The
numeric disjoint-sum face-step theorem transports that cycle into its
740-dart interval in the literal forest, including arbitrary later
crossing and marked-prism blocks.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem.Potts
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram

private theorem cellBlockCodes_crossing
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    (cellBlockCodes requests)[index.val]'(by
      simp only [cellBlockCodes, List.length_append,
        List.length_map]
      omega) = booleanCrossGuardedCode := by
  simp [cellBlockCodes]

private theorem cellBlockCodes_prefix_dartCount
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    (((cellBlockCodes requests).take index.val).map MapCode.dartCount).sum =
      740 * index.val := by
  have hprefix : (cellBlockCodes requests).take index.val =
      (requests.map fun _ => booleanCrossGuardedCode).take index.val := by
    exact List.take_append_of_le_length (by simp)
  rw [hprefix]
  simp [booleanCrossGuardedCode_dartCount, List.sum_replicate]
  omega

private theorem faceRotation_val_congr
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

private theorem rotation_val_congr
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

def crossingOuterDart
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (position : Fin 24) :
    Fin (literalCellForestCode requests).dartCount :=
  ⟨740 * index.val + (booleanCrossGuardedOuterFaceWalk position).val, by
    have hcount : (literalCellForestCode requests).dartCount =
        740 * requests.length +
          330 * (requests.filter fun request => request.2).length := by
      simpa [printedDartBudget, cellTables] using
        literalCellForestCode_dartCount requests
    have hlocal := (booleanCrossGuardedOuterFaceWalk position).isLt
    omega⟩

@[simp] theorem crossingOuterDart_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (position : Fin 24) :
    (crossingOuterDart requests index position).val =
      740 * index.val +
        (booleanCrossGuardedOuterFaceWalk position).val := rfl

theorem crossingOuterDart_injective
    (requests : List ((ℕ × ℕ) × Bool)) :
    Function.Injective (fun point : Fin requests.length × Fin 24 =>
      crossingOuterDart requests point.1 point.2) := by
  intro first second heq
  have hval := congrArg Fin.val heq
  have hfirst := (booleanCrossGuardedOuterFaceWalk first.2).isLt
  have hsecond := (booleanCrossGuardedOuterFaceWalk second.2).isLt
  have hindex : first.1 = second.1 := by
    apply Fin.ext
    simp only [crossingOuterDart_val] at hval
    omega
  have hindexVal := congrArg Fin.val hindex
  have hposition : first.2 = second.2 := by
    apply booleanCrossGuardedOuterFaceWalk_injective
    apply Fin.ext
    simp only [crossingOuterDart_val] at hval
    omega
  exact Prod.ext hindex hposition

/-- The literal forest inherits each guarded crossing's 24-step
exterior face walk at its exact numbered block interval. -/
theorem literalCellForestCode_crossingOuterFaceStep
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (position : Fin 24) :
    (literalCellForestCode requests).faceRotation
        (crossingOuterDart requests index position) =
      crossingOuterDart requests index (position + 1) := by
  let tail := cellBlockCodes requests
  let blockIndex : Fin tail.length := ⟨index.val, by
    simp only [tail, cellBlockCodes, List.length_append,
      List.length_map]
    omega⟩
  have hblock : tail[blockIndex.val] = booleanCrossGuardedCode :=
    cellBlockCodes_crossing requests index
  have hcount : (tail[blockIndex.val]).dartCount = 740 := by
    rw [hblock, booleanCrossGuardedCode_dartCount]
  let localDart : Fin (tail[blockIndex.val]).dartCount :=
    Fin.cast hcount.symm (booleanCrossGuardedOuterFaceWalk position)
  have hprefix :
      ((tail.take blockIndex.val).map MapCode.dartCount).sum =
        740 * index.val :=
    cellBlockCodes_prefix_dartCount requests index
  have hprefix' :
      ((tail.map MapCode.dartCount).take blockIndex.val).sum =
        740 * index.val := by
    simpa only [List.map_take] using hprefix
  have hglobal : (crossingOuterDart requests index position).val =
      emptyBlockCode.dartCount +
        ((tail.take blockIndex.val).map MapCode.dartCount).sum +
          localDart.val := by
    simp [crossingOuterDart, emptyBlockCode, hprefix', localDart]
  have hface := disjointSumList_faceRotation_block_val
    emptyBlockCode tail blockIndex localDart
      (crossingOuterDart requests index position) hglobal
  have hlocal :
      ((tail[blockIndex.val]).faceRotation localDart).val =
        (booleanCrossGuardedOuterFaceWalk (position + 1)).val := by
    exact (faceRotation_val_congr _ _ hblock localDart
      (booleanCrossGuardedOuterFaceWalk position) (by rfl)).trans
        (congrArg Fin.val
          (booleanCrossGuardedOuterFaceWalk_step position))
  apply Fin.ext
  change ((disjointSumList emptyBlockCode tail).faceRotation
      (crossingOuterDart requests index position)).val =
        740 * index.val +
          (booleanCrossGuardedOuterFaceWalk (position + 1)).val
  rw [hlocal] at hface
  simpa [emptyBlockCode, hprefix'] using hface

/-- Initial boundary semiconjugacy on the compact carrier with 24
positions per guarded crossing. Marked prisms lie outside its image. -/
theorem literalCellForestCode_crossingBoundaryStep
    (requests : List ((ℕ × ℕ) × Bool))
    (point : Fin requests.length × Fin 24) :
    (literalCellForestCode requests).faceRotation
        (crossingOuterDart requests point.1 point.2) =
      crossingOuterDart requests point.1 (point.2 + 1) :=
  literalCellForestCode_crossingOuterFaceStep requests point.1 point.2

/-- The forest rotation at a dart in one guarded crossing is that
crossing's local rotation, shifted by exactly 740 times its index. -/
theorem literalCellForestCode_crossingRotation_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length)
    (localDart0 : Fin 740)
    (global : Fin (literalCellForestCode requests).dartCount)
    (hglobal : global.val = 740 * index.val + localDart0.val) :
    ((literalCellForestCode requests).rotation global).val =
      740 * index.val + (booleanCrossGuardedCode.rotation localDart0).val := by
  let tail := cellBlockCodes requests
  let blockIndex : Fin tail.length := ⟨index.val, by
    simp only [tail, cellBlockCodes, List.length_append,
      List.length_map]
    omega⟩
  have hblock : tail[blockIndex.val] = booleanCrossGuardedCode :=
    cellBlockCodes_crossing requests index
  have hcount : (tail[blockIndex.val]).dartCount = 740 := by
    rw [hblock, booleanCrossGuardedCode_dartCount]
  let localDart : Fin (tail[blockIndex.val]).dartCount :=
    Fin.cast hcount.symm localDart0
  have hprefix :
      ((tail.take blockIndex.val).map MapCode.dartCount).sum =
        740 * index.val :=
    cellBlockCodes_prefix_dartCount requests index
  have hprefix' :
      ((tail.map MapCode.dartCount).take blockIndex.val).sum =
        740 * index.val := by
    simpa only [List.map_take] using hprefix
  have hglobal' : global.val =
      emptyBlockCode.dartCount +
        ((tail.take blockIndex.val).map MapCode.dartCount).sum +
          localDart.val := by
    simp [emptyBlockCode, hglobal, hprefix', localDart]
  have hrotate := disjointSumList_rotation_block_val
    emptyBlockCode tail blockIndex localDart global hglobal'
  have hlocal :
      ((tail[blockIndex.val]).rotation localDart).val =
        (booleanCrossGuardedCode.rotation localDart0).val :=
    rotation_val_congr _ _ hblock localDart localDart0 (by rfl)
  simpa [literalCellForestCode, emptyBlockCode, hprefix',
    hlocal] using hrotate

def crossingSignalPosition : Fin 4 → Fin 24 :=
  ![0, 6, 12, 18]

theorem crossingSignalPosition_outerWalk (side : Fin 4) :
    booleanCrossGuardedOuterFaceWalk (crossingSignalPosition side) =
      booleanCrossGuardedSignalPort side := by
  fin_cases side <;> rfl

def crossingSignalCorner
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (literalCellForestCode requests).dartCount :=
  ⟨740 * index.val + (guardedCrossing_signalPredecessor side).val, by
    have hcount : (literalCellForestCode requests).dartCount =
        740 * requests.length +
          330 * (requests.filter fun request => request.2).length := by
      simpa [printedDartBudget, cellTables] using
        literalCellForestCode_dartCount requests
    have hlocal := (guardedCrossing_signalPredecessor side).isLt
    omega⟩

@[simp] theorem crossingSignalCorner_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (crossingSignalCorner requests index side).val =
      740 * index.val +
        (guardedCrossing_signalPredecessor side).val := rfl

theorem literalCellForestCode_signalCornerRotation
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (literalCellForestCode requests).rotation
        (crossingSignalCorner requests index side) =
      crossingOuterDart requests index
        (crossingSignalPosition side) := by
  have hrotate := literalCellForestCode_crossingRotation_val
    requests index (guardedCrossing_signalPredecessor side)
      (crossingSignalCorner requests index side) rfl
  have hlocal := guardedCrossing_signalPredecessor_rotation side
  apply Fin.ext
  simpa [crossingOuterDart, hlocal,
    crossingSignalPosition_outerWalk] using hrotate

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
