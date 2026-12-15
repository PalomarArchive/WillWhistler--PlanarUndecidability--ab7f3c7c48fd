module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestFirstReturn
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellForestPorts
public import Undec.Core.Holant.Source.MapMarkedFirstReturnIndexed

/-!
# The literal indexed Hunt ports realize the forest return

The generic variable-size forest certificate is read here at the
source-paid numeric port of any indexed 64- or 66-dart cell. No
assumption about a uniform block size enters the port equation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.MarkedFirstReturnMap

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def forestTail
    (requests : List ((ℕ × ℕ) × Bool)) :
    List MarkedFirstReturnMap :=
  requests.map fun request => huntMarkedFirstReturnCell request.2

private def forestIndex
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    Fin (forestTail requests).length :=
  ⟨index.val, by simp [forestTail]⟩

private def forestLocalPort
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin ((forestTail requests)[(forestIndex requests index).val].code.dartCount) :=
  ⟨(huntCellLocalPort requests[index.val].2 side).val, by
    simp only [forestTail, forestIndex, List.getElem_map]
    rw [huntMarkedFirstReturnCell_code, huntCellCode_dartCount]
    exact (huntCellLocalPort requests[index.val].2 side).isLt⟩

private theorem forestTail_get
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    (forestTail requests)[(forestIndex requests index).val] =
      huntMarkedFirstReturnCell requests[index.val].2 := by
  simp [forestTail, forestIndex]

private theorem forestLocalPort_marked
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    forestLocalPort requests index side ∈
      (forestTail requests)[(forestIndex requests index).val].marked := by
  induction requests with
  | nil => exact Fin.elim0 index
  | cons request rest ih =>
      cases index using Fin.cases with
      | zero =>
          rcases request with ⟨coords, mark⟩
          cases mark
          · change huntWeakCrossoverPort side ∈
              Set.range huntWeakCrossoverPort
            exact ⟨side, rfl⟩
          · change huntMarkedCellPort side ∈
              Set.range huntMarkedCellPort
            exact ⟨side, rfl⟩
      | succ index =>
          change forestLocalPort rest index side ∈
            (forestTail rest)[(forestIndex rest index).val].marked
          exact ih index

private theorem forestLocalPort_next
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (forestTail requests)[(forestIndex requests index).val].next
        (forestLocalPort requests index side) =
      forestLocalPort requests index (side + 1) := by
  induction requests with
  | nil => exact Fin.elim0 index
  | cons request rest ih =>
      cases index using Fin.cases with
      | zero =>
          rcases request with ⟨coords, mark⟩
          cases mark
          · change huntCellPortReturn false
                (huntWeakCrossoverPort side) =
              huntWeakCrossoverPort (side + 1)
            exact huntCellPortReturn_apply false side
          · change huntCellPortReturn true
                (huntMarkedCellPort side) =
              huntMarkedCellPort (side + 1)
            exact huntCellPortReturn_apply true side
      | succ index =>
          change (forestTail rest)[(forestIndex rest index).val].next
              (forestLocalPort rest index side) =
            forestLocalPort rest index (side + 1)
          exact ih index

private theorem forestBlockPort_eq_numeric
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    blockDart huntMarkedFirstReturnEmpty (forestTail requests)
      (forestIndex requests index)
      (forestLocalPort requests index side) =
        Fin.cast (congrArg MapCode.dartCount
          (huntMarkedForestData_code requests).symm)
          (huntCellForestPort requests index side) := by
  apply Fin.ext
  simp only [blockDart, forestTail, forestIndex,
    forestLocalPort, huntMarkedFirstReturnEmpty,
    List.map_map, Function.comp_def, Fin.val_cast,
    huntCellForestPort_val, huntCellBlockOffset]
  simp only [huntCellEmptyCode, zero_add]
  have hmaps :
      requests.map (fun x => (huntMarkedFirstReturnCell x.2).code.dartCount) =
      requests.map (fun request => huntCellDartCount request.2) := by
    apply List.map_congr_left
    intro request _
    rw [huntMarkedFirstReturnCell_code, huntCellCode_dartCount]
  rw [hmaps]

/-- Every published numeric signal port belongs to the certified
marked set of the actual variable-size forest. -/
theorem huntMarkedForestPort_mem
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin.cast (congrArg MapCode.dartCount
      (huntMarkedForestData_code requests).symm)
      (huntCellForestPort requests index side) ∈
        (huntMarkedForestData requests).marked := by
  have hlocal := forestLocalPort_marked requests index side
  have hblock := disjointSumList_block_marked
    huntMarkedFirstReturnEmpty (forestTail requests)
    (forestIndex requests index)
    (forestLocalPort requests index side) hlocal
  change blockDart huntMarkedFirstReturnEmpty (forestTail requests)
      (forestIndex requests index)
      (forestLocalPort requests index side) ∈
        (huntMarkedForestData requests).marked at hblock
  rw [forestBlockPort_eq_numeric] at hblock
  exact hblock

/-- The marked forest first-return sends an indexed W,N,E,S port to
its next side, matching the physical clockwise order. -/
theorem huntMarkedForestPort_next
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntMarkedForestData requests).next
      (Fin.cast (congrArg MapCode.dartCount
        (huntMarkedForestData_code requests).symm)
        (huntCellForestPort requests index side)) =
      Fin.cast (congrArg MapCode.dartCount
        (huntMarkedForestData_code requests).symm)
        (huntCellForestPort requests index (side + 1)) := by
  have hblock := disjointSumList_block_next
    huntMarkedFirstReturnEmpty (forestTail requests)
    (forestIndex requests index)
    (forestLocalPort requests index side)
  rw [forestLocalPort_next] at hblock
  rw [forestBlockPort_eq_numeric, forestBlockPort_eq_numeric] at hblock
  exact hblock

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
