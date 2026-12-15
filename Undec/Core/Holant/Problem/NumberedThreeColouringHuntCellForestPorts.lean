module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellOffsets
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedRotation
public import Mathlib.Tactic

/-!
# Literal Hunt forest corners and ports

The source-paid block offsets designate the same darts in the typed
disjoint-sum map. Every exterior corner rotates to its stated signal
port, for either 64-dart unmarked or 66-dart marked cells.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem huntCellBlockCodes_length
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellBlockCodes requests).length = requests.length := by
  simp [huntCellBlockCodes]

private theorem huntCellBlockCodes_get
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    (huntCellBlockCodes requests)[index.val]'(by
      rw [huntCellBlockCodes_length]; exact index.isLt) =
      huntCellCode requests[index.val].2 := by
  simp [huntCellBlockCodes]

private theorem huntCellBlockCodes_lengths
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellBlockCodes requests).map MapCode.dartCount =
      requests.map (fun request => huntCellDartCount request.2) := by
  simp [huntCellBlockCodes, List.map_map, Function.comp_def,
    huntCellCode_dartCount]

private def huntCellBlockIndex
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    Fin (huntCellBlockCodes requests).length :=
  ⟨index.val, by rw [huntCellBlockCodes_length]; exact index.isLt⟩

private def huntCellBlockLocal
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length)
    (dart : Fin (huntCellDartCount requests[index.val].2)) :
    Fin (huntCellBlockCodes requests)[(huntCellBlockIndex requests index).val].dartCount :=
  ⟨dart.val, by
    simpa [huntCellBlockIndex, huntCellBlockCodes,
      huntCellCode_dartCount] using dart.isLt⟩

private theorem huntCellCodeEq_localRotation
    (code : MapCode) (marked : Bool)
    (hcode : code = huntCellCode marked) (side : Fin 4) :
    code.rotation
      ⟨(huntCellLocalCorner marked side).val, by
        rw [hcode, huntCellCode_dartCount]
        exact (huntCellLocalCorner marked side).isLt⟩ =
      ⟨(huntCellLocalPort marked side).val, by
        rw [hcode, huntCellCode_dartCount]
        exact (huntCellLocalPort marked side).isLt⟩ := by
  subst code
  exact huntCellLocalCorner_target marked side

private theorem huntCellBlockLocal_rotation
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellBlockCodes requests)[(huntCellBlockIndex requests index).val].rotation
      (huntCellBlockLocal requests index
        (huntCellLocalCorner requests[index.val].2 side)) =
      huntCellBlockLocal requests index
        (huntCellLocalPort requests[index.val].2 side) := by
  have hcode :
      (huntCellBlockCodes requests)[(huntCellBlockIndex requests index).val] =
        huntCellCode requests[index.val].2 := by
    simpa [huntCellBlockIndex] using huntCellBlockCodes_get requests index
  exact huntCellCodeEq_localRotation _ _ hcode side

private theorem huntCellBlockDart_eq_forest
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length)
    (dart : Fin (huntCellDartCount requests[index.val].2)) :
    disjointSumListBlockDart huntCellEmptyCode
      (huntCellBlockCodes requests)
      (huntCellBlockIndex requests index)
      (huntCellBlockLocal requests index dart) =
      ⟨huntCellBlockOffset requests index.val + dart.val, by
        change huntCellBlockOffset requests index.val + dart.val <
          (huntCellForestCode requests).dartCount
        rw [huntCellForestCode_dartCount]
        have hbound := huntCellBlockOffset_succ_le_total
          requests index.val index.isLt
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left dart.isLt _)
          (by simpa [Nat.add_assoc] using hbound)⟩ := by
  apply Fin.ext
  simp only [disjointSumListBlockDart, huntCellBlockLocal,
    huntCellEmptyCode, zero_add]
  rw [huntCellBlockCodes_lengths]
  rfl

/-- The literal exterior predecessor corner targets the numbered
signal port in the complete, variable-size Hunt cell forest. -/
theorem huntCellForestCorner_target
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (huntCellForestCode requests).rotation
      (huntCellForestCorner requests index side) =
        huntCellForestPort requests index side := by
  let blockIndex := huntCellBlockIndex requests index
  let localCorner := huntCellBlockLocal requests index
    (huntCellLocalCorner requests[index.val].2 side)
  let localPort := huntCellBlockLocal requests index
    (huntCellLocalPort requests[index.val].2 side)
  have hrotation := disjointSumList_rotation_block
    huntCellEmptyCode (huntCellBlockCodes requests)
    blockIndex localCorner
  have hlocal :
      (huntCellBlockCodes requests)[blockIndex.val].rotation
        localCorner = localPort :=
    huntCellBlockLocal_rotation requests index side
  have hcorner :
      disjointSumListBlockDart huntCellEmptyCode
        (huntCellBlockCodes requests) blockIndex localCorner =
      huntCellForestCorner requests index side := by
    apply Fin.ext
    simpa only [huntCellForestCorner_val] using congrArg Fin.val
      (huntCellBlockDart_eq_forest requests index
        (huntCellLocalCorner requests[index.val].2 side))
  have hport :
      disjointSumListBlockDart huntCellEmptyCode
        (huntCellBlockCodes requests) blockIndex localPort =
      huntCellForestPort requests index side := by
    apply Fin.ext
    simpa only [huntCellForestPort_val] using congrArg Fin.val
      (huntCellBlockDart_eq_forest requests index
        (huntCellLocalPort requests[index.val].2 side))
  change (disjointSumList huntCellEmptyCode
    (huntCellBlockCodes requests)).rotation _ = _
  rw [← hcorner, ← hport, ← hlocal]
  exact hrotation

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
