module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedVertexOrbit
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestColourSplit
public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntPortVertexSeparation

/-!
# Initial vertex separation of numbered Hunt ports

Every cell side denotes a distinct physical vertex. Distinct cells
are disjoint summands, and the variable 64/66-dart offsets are the
exact indexed summand inclusions.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem.Potts
open NumberedThreeColouringHuntCellTablesProgram

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem huntCellBlocks_wellFormed
    (requests : List ((ℕ × ℕ) × Bool)) :
    ∀ code ∈ huntCellBlockCodes requests, code.WellFormed := by
  intro code hcode
  obtain ⟨request, _, rfl⟩ := List.mem_map.mp hcode
  exact (huntCellCode_isPlanar request.2).1

/-- The arithmetic offset of a marked or unmarked cell is exactly its
typed block inclusion in the forest. -/
theorem huntForestPort_eq_indexedBlockDart
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    huntCellForestPort requests index side =
      disjointSumListBlockDart huntCellEmptyCode
        (huntCellBlockCodes requests)
        (huntForestCellBlockIndex requests index)
        (huntForestCellLocalPort requests index side) := by
  apply Fin.ext
  simp only [disjointSumListBlockDart, huntCellForestPort_val,
    huntCellEmptyCode, zero_add,
    huntForestCellBlockIndex, huntForestCellLocalPort,
    huntCellBlockOffset]
  have hlengths :
      (huntCellBlockCodes requests).map MapCode.dartCount =
        requests.map (fun request => huntCellDartCount request.2) := by
    simp [huntCellBlockCodes, List.map_map,
      Function.comp_def, huntCellCode_dartCount]
  rw [hlengths]

private theorem huntCellCodeEq_ports_notSameVertex
    (code : MapCode) (marked : Bool)
    (hcode : code = huntCellCode marked)
    (hwell : code.WellFormed)
    (firstSide secondSide : Fin 4)
    (hside : firstSide ≠ secondSide)
    (first second : Fin code.dartCount)
    (hfirst : first.val = (huntCellLocalPort marked firstSide).val)
    (hsecond : second.val = (huntCellLocalPort marked secondSide).val) :
    ¬(code.rotationPermutation hwell).SameCycle first second := by
  subst code
  have ha : first = Fin.cast (huntCellCode_dartCount marked).symm
      (huntCellLocalPort marked firstSide) := Fin.ext (by simpa using hfirst)
  have hb : second = Fin.cast (huntCellCode_dartCount marked).symm
      (huntCellLocalPort marked secondSide) := Fin.ext (by simpa using hsecond)
  rw [ha, hb]
  cases marked with
  | false =>
      have hportA : Fin.cast (huntCellCode_dartCount false).symm
          (huntCellLocalPort false firstSide) =
            huntWeakCrossoverPort firstSide := Fin.ext rfl
      have hportB : Fin.cast (huntCellCode_dartCount false).symm
          (huntCellLocalPort false secondSide) =
            huntWeakCrossoverPort secondSide := Fin.ext rfl
      rw [hportA, hportB]
      simpa [huntCellCode, huntOptionalMarkedCellInput,
        huntWeakCrossoverInput, huntOptionalMarkedCellPort] using
          huntOptionalMarkedCellPort_notSameVertex
            false firstSide secondSide hside
  | true =>
      have hportA : Fin.cast (huntCellCode_dartCount true).symm
          (huntCellLocalPort true firstSide) =
            huntMarkedCellPort firstSide := Fin.ext rfl
      have hportB : Fin.cast (huntCellCode_dartCount true).symm
          (huntCellLocalPort true secondSide) =
            huntMarkedCellPort secondSide := Fin.ext rfl
      rw [hportA, hportB]
      simpa [huntCellCode, huntOptionalMarkedCellInput,
        huntMarkedCellInput, huntMarkedCellCode,
        huntOptionalMarkedCellPort] using
          huntOptionalMarkedCellPort_notSameVertex
            true firstSide secondSide hside

/-- All distinct `(cell index, side)` labels name distinct initial
vertex orbits in the actual variable-size forest. -/
theorem huntForestPort_notSameVertex_of_ne
    (requests : List ((ℕ × ℕ) × Bool))
    (firstIndex secondIndex : Fin requests.length)
    (firstSide secondSide : Fin 4)
    (hne : (firstIndex, firstSide) ≠ (secondIndex, secondSide)) :
    ¬ ((huntCellForestCode requests).rotationPermutation
      (huntCellForestCode_isPlanar requests).1).SameCycle
        (huntCellForestPort requests firstIndex firstSide)
        (huntCellForestPort requests secondIndex secondSide) := by
  have hhead : huntCellEmptyCode.WellFormed :=
    huntCellEmptyCode_isPlanar.1
  have htail := huntCellBlocks_wellFormed requests
  rw [huntForestPort_eq_indexedBlockDart,
    huntForestPort_eq_indexedBlockDart]
  by_cases hindex : firstIndex = secondIndex
  · subst secondIndex
    have hside : firstSide ≠ secondSide := by
      intro heq
      exact hne (by simp [heq])
    have hblock := (disjointSumList_sameVertex_block_iff
      huntCellEmptyCode (huntCellBlockCodes requests)
      hhead htail (huntForestCellBlockIndex requests firstIndex)
      (huntForestCellLocalPort requests firstIndex firstSide)
      (huntForestCellLocalPort requests firstIndex secondSide)).not
    have hcode : (huntCellBlockCodes requests)[
        (huntForestCellBlockIndex requests firstIndex).val] =
          huntCellCode requests[firstIndex.val].2 := by
      simp [huntCellBlockCodes, huntForestCellBlockIndex]
    exact hblock.mpr (huntCellCodeEq_ports_notSameVertex
      _ requests[firstIndex.val].2 hcode
      (htail _ (List.getElem_mem ..))
      firstSide secondSide hside
      (huntForestCellLocalPort requests firstIndex firstSide)
      (huntForestCellLocalPort requests firstIndex secondSide)
      rfl rfl)
  · have hindices :
        huntForestCellBlockIndex requests firstIndex ≠
          huntForestCellBlockIndex requests secondIndex := by
      intro heq
      exact hindex (Fin.ext (by
        simpa [huntForestCellBlockIndex] using congrArg Fin.val heq))
    exact disjointSumList_notSameVertex_blocks_of_ne
      huntCellEmptyCode (huntCellBlockCodes requests)
      hhead htail
      (huntForestCellBlockIndex requests firstIndex)
      (huntForestCellBlockIndex requests secondIndex) hindices
      (huntForestCellLocalPort requests firstIndex firstSide)
      (huntForestCellLocalPort requests secondIndex secondSide)

/-- The source-paid predecessor corners of two distinct cell sides are
also in different initial vertex orbits. -/
theorem huntForestCorner_notSameVertex_of_ne
    (requests : List ((ℕ × ℕ) × Bool))
    (firstIndex secondIndex : Fin requests.length)
    (firstSide secondSide : Fin 4)
    (hne : (firstIndex, firstSide) ≠ (secondIndex, secondSide)) :
    ¬ ((huntCellForestCode requests).rotationPermutation
      (huntCellForestCode_isPlanar requests).1).SameCycle
        (huntCellForestCorner requests firstIndex firstSide)
        (huntCellForestCorner requests secondIndex secondSide) := by
  let p := (huntCellForestCode requests).rotationPermutation
    (huntCellForestCode_isPlanar requests).1
  have hfirst : p.SameCycle
      (huntCellForestCorner requests firstIndex firstSide)
      (huntCellForestPort requests firstIndex firstSide) := by
    have h := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl p
        (huntCellForestCorner requests firstIndex firstSide))
    simpa only [p, MapCode.rotationPermutation_apply,
      huntCellForestCorner_target] using h
  have hsecond : p.SameCycle
      (huntCellForestCorner requests secondIndex secondSide)
      (huntCellForestPort requests secondIndex secondSide) := by
    have h := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl p
        (huntCellForestCorner requests secondIndex secondSide))
    simpa only [p, MapCode.rotationPermutation_apply,
      huntCellForestCorner_target] using h
  intro hsame
  exact huntForestPort_notSameVertex_of_ne requests
    firstIndex secondIndex firstSide secondSide hne
    (hfirst.symm.trans (hsame.trans hsecond))

end Undec.Core.Holant.Problem
