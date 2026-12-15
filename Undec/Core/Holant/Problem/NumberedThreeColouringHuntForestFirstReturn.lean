module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntPortFirstReturn
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellOffsets
public import Undec.Core.Holant.Source.MapMarkedFirstReturnForest

/-!
# Marked port return of the source-paid Hunt cell forest

The forest is exactly the existing row-major `huntCellForestCode` with
64- or 66-dart blocks according to each printed mark. Each block
contributes its four actual exterior port darts. The entire forest
therefore carries a certified first-return permutation on its marked
port set before any intercell join.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def huntMarkedFirstReturnCell : Bool → MarkedFirstReturnMap
  | false =>
      { code := huntWeakCrossoverCode
        wellFormed := huntWeakCrossoverCode_isPlane.1
        marked := huntCellPortMarked false
        next := huntCellPortReturn false
        firstReturn := huntCellPort_firstReturn false }
  | true =>
      { code := huntMarkedCellCode
        wellFormed := huntMarkedCellCode_isPlane.1
        marked := huntCellPortMarked true
        next := huntCellPortReturn true
        firstReturn := huntCellPort_firstReturn true }

theorem huntMarkedFirstReturnCell_code (marked : Bool) :
    (huntMarkedFirstReturnCell marked).code = huntCellCode marked := by
  cases marked <;> rfl

def huntMarkedFirstReturnEmpty : MarkedFirstReturnMap where
  code := huntCellEmptyCode
  wellFormed := by decide
  marked := ∅
  next := 1
  firstReturn := by
    intro point hpoint
    exact False.elim hpoint

/-- Fold the exact source-paid block list and retain its marked
port-return certificate. -/
def huntMarkedForestData
    (requests : List ((ℕ × ℕ) × Bool)) :
    MarkedFirstReturnMap :=
  MarkedFirstReturnMap.disjointSumList huntMarkedFirstReturnEmpty
    (requests.map fun request => huntMarkedFirstReturnCell request.2)

/-- The certified forest has precisely the already printed `MapCode`;
no reordered block list or surrogate embedding is used. -/
theorem huntMarkedForestData_code
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntMarkedForestData requests).code =
      huntCellForestCode requests := by
  unfold huntMarkedForestData huntCellForestCode
  rw [MarkedFirstReturnMap.disjointSumList_code]
  simp only [huntMarkedFirstReturnEmpty, huntCellBlockCodes,
    List.map_map, Function.comp_def]
  apply congrArg (List.foldl MapCode.disjointSum huntCellEmptyCode)
  apply List.map_congr_left
  intro request _
  exact huntMarkedFirstReturnCell_code request.2

/-- The actual printed disjoint forest has a first-return certificate
on the union of all physical port darts. -/
theorem huntMarkedForestData_firstReturn
    (requests : List ((ℕ × ℕ) × Bool)) :
    FirstReturnOnMarked
      ((huntMarkedForestData requests).code.facePermutation
        (huntMarkedForestData requests).wellFormed)
      (huntMarkedForestData requests).marked
      (huntMarkedForestData requests).next :=
  (huntMarkedForestData requests).firstReturn

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
