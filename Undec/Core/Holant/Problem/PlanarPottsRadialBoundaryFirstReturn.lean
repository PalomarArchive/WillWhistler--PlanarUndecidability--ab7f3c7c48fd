module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPhysicalIntermediate
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding

/-!
# First boundary return in the radial tile

The incoming-blue return permutation reaches the next oriented
boundary port in one step at a corner and in two steps along a side.
The intermediate step along a side is not a boundary port.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source.Permutation

private theorem adjacentPhysical
    (k : ℕ) (hk : 0 < k) (block : Fin 4) (i : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (block, ⟨i.val, by have := i.isLt; omega⟩)))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (block, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  fin_cases block
  · exact radialTileInReturn_block0_adjacent k hk i
  · exact radialTileInReturn_block1_adjacent k hk i
  · exact radialTileInReturn_block2_adjacent k hk i
  · exact radialTileInReturn_block3_adjacent k hk i

private theorem adjacentIntermediate
    (k : ℕ) (hk : 0 < k) (block : Fin 4) (i : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (block, ⟨i.val, by have := i.isLt; omega⟩)))) := by
  fin_cases block
  · exact radialTileInReturn_block0_intermediate_not_boundary k hk i
  · exact radialTileInReturn_block1_intermediate_not_boundary k hk i
  · exact radialTileInReturn_block2_intermediate_not_boundary k hk i
  · exact radialTileInReturn_block3_intermediate_not_boundary k hk i

private theorem cornerPhysical
    (k : ℕ) (hk : 0 < k) (block : Fin 3) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨block.val, by have := block.isLt; omega⟩,
            ⟨k - 1, by omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨block.val + 1, by have := block.isLt; omega⟩,
          ⟨0, hk⟩)) := by
  fin_cases block
  · exact radialTileInReturn_block0_corner k hk
  · exact radialTileInReturn_block1_corner k hk
  · exact radialTileInReturn_block2_corner k hk

/-- The oriented port successor is the first return of the
incoming-blue permutation to the boundary-port slots. -/
theorem radialBoundaryPort_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding (radialTileInBlueReturnSlot k hk)
      (radialBoundaryNext k) (radialBoundaryPortSlot hk) := by
  intro port
  obtain ⟨⟨block, index⟩, rfl⟩ :=
    (radialBoundaryBlockPortEquiv k).surjective port
  by_cases hnonlast : index.val + 1 < k
  · let i : Fin (k - 1) := ⟨index.val, by omega⟩
    have hi : (⟨i.val, by have := i.isLt; omega⟩ : Fin k) = index :=
      Fin.ext rfl
    have hphysical := adjacentPhysical k hk block i
    have hnext := radialBoundaryNext_block_adjacent k hk block i
    rw [hi] at hphysical hnext
    refine ⟨2, by omega, ?_, ?_⟩
    · rw [hnext]
      simpa [pow_two, Equiv.Perm.mul_apply] using hphysical
    · intro step hpositive hshort other heq
      have hstep : step = 1 := by omega
      subst step
      have hnot := adjacentIntermediate k hk block i
      rw [hi] at hnot
      exact hnot ⟨other, by simpa using heq.symm⟩
  · have hindex : index = (⟨k - 1, by omega⟩ : Fin k) := by
      apply Fin.ext
      change index.val = k - 1
      have := index.isLt
      omega
    by_cases hblock : block.val < 3
    · let b : Fin 3 := ⟨block.val, hblock⟩
      have hb : block = (⟨b.val, by have := b.isLt; omega⟩ : Fin 4) :=
        Fin.ext rfl
      refine ⟨1, by omega, ?_, ?_⟩
      · rw [pow_one, hindex, hb]
        rw [radialBoundaryNext_block_corner k hk b]
        exact cornerPhysical k hk b
      · intro step hpositive hshort
        omega
    · have hb : block = (⟨3, by decide⟩ : Fin 4) := by
        apply Fin.ext
        change block.val = 3
        have := block.isLt
        omega
      refine ⟨1, by omega, ?_, ?_⟩
      · rw [pow_one, hindex, hb]
        rw [radialBoundaryNext_block_wrap k hk]
        exact radialTileInReturn_block3_corner k hk
      · intro step hpositive hshort
        omega

end Undec.Core.Holant.Problem
