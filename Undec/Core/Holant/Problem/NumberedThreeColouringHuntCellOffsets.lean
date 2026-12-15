module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumList
public import Mathlib.Tactic

/-!
# Typed ports in the numbered Hunt cell forest

The initial forest puts one 64- or 66-dart block at each checked
lower-triangular request, in request order. Offsets use the actual
prefix lengths, so marked cells shift every later block by two darts.
The code only allocates blocks; no planar intercell join is asserted.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def huntCellLocalPort (marked : Bool) (side : Fin 4) :
    Fin (huntCellDartCount marked) := by
  cases marked
  · exact huntWeakCrossoverPort side
  · exact huntMarkedCellPort side

def huntCellLocalCorner (marked : Bool) (side : Fin 4) :
    Fin (huntCellDartCount marked) := by
  cases marked
  · exact huntUnmarkedCellPortCorner side
  · exact huntMarkedCellPortCorner side

theorem huntCellLocalCorner_target (marked : Bool) (side : Fin 4) :
    (huntCellCode marked).rotation
      (Fin.cast (huntCellCode_dartCount marked).symm
        (huntCellLocalCorner marked side)) =
      Fin.cast (huntCellCode_dartCount marked).symm
        (huntCellLocalPort marked side) := by
  cases marked
  · exact huntUnmarkedCellPortCorner_target side
  · exact huntMarkedCellPortCorner_target side

def huntCellEmptyCode : MapCode := ⟨0, id, id⟩

theorem huntCellEmptyCode_isPlanar : huntCellEmptyCode.IsPlanar := by
  decide

def huntCellBlockCodes
    (requests : List ((ℕ × ℕ) × Bool)) : List MapCode :=
  requests.map fun request => huntCellCode request.2

def huntCellForestCode
    (requests : List ((ℕ × ℕ) × Bool)) : MapCode :=
  disjointSumList huntCellEmptyCode (huntCellBlockCodes requests)

theorem huntCellCode_isPlanar (marked : Bool) :
    (huntCellCode marked).IsPlanar := by
  cases marked
  · exact (huntWeakCrossoverCode.isPlanar_iff_isPlane_of_connected
      huntWeakCrossoverCode_isPlane.2.2.1
      huntWeakCrossoverCode_isPlane.2.1).mpr
        huntWeakCrossoverCode_isPlane
  · exact (huntMarkedCellCode.isPlanar_iff_isPlane_of_connected
      huntMarkedCellCode_isPlane.2.2.1
      huntMarkedCellCode_isPlane.2.1).mpr
        huntMarkedCellCode_isPlane

theorem huntCellForestCode_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestCode requests).IsPlanar := by
  exact disjointSumList_isPlanar huntCellEmptyCode
    (huntCellBlockCodes requests) huntCellEmptyCode_isPlanar
    (by
      intro code hcode
      obtain ⟨request, _, rfl⟩ := List.mem_map.mp hcode
      exact huntCellCode_isPlanar request.2)

theorem huntCellForestCode_dartCount
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestCode requests).dartCount =
      huntCellPrintedDarts requests := by
  rw [huntCellForestCode, disjointSumList_dartCount]
  simp only [huntCellEmptyCode, huntCellBlockCodes,
    huntCellPrintedDarts, List.map_map, Function.comp_def,
    zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro request _
  exact huntCellCode_dartCount request.2

def huntCellBlockOffset
    (requests : List ((ℕ × ℕ) × Bool)) (index : ℕ) : ℕ :=
  ((requests.map fun request => huntCellDartCount request.2).take index).sum

theorem huntCellPrintedDarts_formula
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellPrintedDarts requests =
      64 * requests.length +
        2 * (requests.filter fun request => request.2).length := by
  induction requests with
  | nil => simp [huntCellPrintedDarts]
  | cons request rest ih =>
      rcases request with ⟨coordinates, marked⟩
      simp only [huntCellPrintedDarts, List.map_cons,
        List.sum_cons, List.length_cons] at ih ⊢
      cases marked <;>
        simp [huntCellDartCount] at * <;> omega

theorem huntCellBlockOffset_formula
    (requests : List ((ℕ × ℕ) × Bool)) (index : ℕ) :
    huntCellBlockOffset requests index =
      64 * (requests.take index).length +
        2 * ((requests.take index).filter
          fun request => request.2).length := by
  rw [huntCellBlockOffset, ← List.map_take]
  change huntCellPrintedDarts (requests.take index) = _
  exact huntCellPrintedDarts_formula _

theorem huntCellBlockOffset_succ_le_total
    (requests : List ((ℕ × ℕ) × Bool))
    (index : ℕ) (hindex : index < requests.length) :
    huntCellBlockOffset requests index +
      huntCellDartCount requests[index].2 ≤
        huntCellPrintedDarts requests := by
  let lengths := requests.map fun request => huntCellDartCount request.2
  have hindex' : index < lengths.length := by
    simpa [lengths] using hindex
  have htake := List.sum_take_succ lengths index hindex'
  have hsplit :
      (lengths.take (index + 1)).sum ≤ lengths.sum := by
    calc
      _ ≤ (lengths.take (index + 1)).sum +
          (lengths.drop (index + 1)).sum := Nat.le_add_right _ _
      _ = lengths.sum := by
        rw [← List.sum_append, List.take_append_drop]
  change (lengths.take index).sum +
    huntCellDartCount requests[index].2 ≤ lengths.sum
  rw [← List.getElem_map (fun request => huntCellDartCount request.2)
    (l := requests) (i := index)]
  exact htake ▸ hsplit

def huntCellForestPort
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellForestCode requests).dartCount :=
  ⟨huntCellBlockOffset requests index.val +
      (huntCellLocalPort requests[index.val].2 side).val,
    by
      rw [huntCellForestCode_dartCount]
      have hbound := huntCellBlockOffset_succ_le_total
        requests index.val index.isLt
      have hlocal :=
        (huntCellLocalPort requests[index.val].2 side).isLt
      omega⟩

def huntCellForestCorner
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellForestCode requests).dartCount :=
  ⟨huntCellBlockOffset requests index.val +
      (huntCellLocalCorner requests[index.val].2 side).val,
    by
      rw [huntCellForestCode_dartCount]
      have hbound := huntCellBlockOffset_succ_le_total
        requests index.val index.isLt
      have hlocal :=
        (huntCellLocalCorner requests[index.val].2 side).isLt
      omega⟩

@[simp] theorem huntCellForestPort_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellForestPort requests index side).val =
      huntCellBlockOffset requests index.val +
        (huntCellLocalPort requests[index.val].2 side).val := rfl

@[simp] theorem huntCellForestCorner_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellForestCorner requests index side).val =
      huntCellBlockOffset requests index.val +
        (huntCellLocalCorner requests[index.val].2 side).val := rfl

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
