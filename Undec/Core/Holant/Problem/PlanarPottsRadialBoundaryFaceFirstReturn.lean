module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryFirstReturn
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingComposition

/-!
# Full-face first returns through radial boundary ports

The full-tile face permutation first returns to incoming blue darts,
and those darts first return to boundary ports in the oriented four-side
order. The composite first return gives the exact cyclic order of
boundary ports on their face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source.Permutation

private theorem faceToIncomingSlots
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      (radialTileFacePermutation k hk)
      (radialTileInBlueReturnSlot k hk)
      (fun slot : RadialTileSlot k =>
        (Sum.inl
          ((radialTileVertexLabelEquiv k hk).symm slot, 1) :
            RadialTileDart k)) := by
  intro slot
  let e := radialTileVertexLabelEquiv k hk
  obtain ⟨length, hpositive, hfinish, havoid⟩ :=
    radialTileInBlueReturn_firstReturn k hk (e.symm slot)
  refine ⟨length, hpositive, ?_, ?_⟩
  · have hconj :
        e.symm (radialTileInBlueReturnSlot k hk slot) =
          radialTileInBlueReturn k hk (e.symm slot) := by
        simp [radialTileInBlueReturnSlot, e]
    change (radialTileFacePermutation k hk ^ length)
      (.inl (e.symm slot, 1)) =
        .inl (e.symm (radialTileInBlueReturnSlot k hk slot), 1)
    rw [hconj]
    exact hfinish
  · intro step hstep hshort other
    exact havoid step hstep hshort (e.symm other)

/-- The full face walk first reaches the next boundary port in the
oriented cyclic order. -/
theorem radialTileFace_boundaryPort_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      (radialTileFacePermutation k hk)
      (radialBoundaryNext k)
      (fun port : RadialBoundaryPort k =>
        (Sum.inl
          ((radialTileVertexLabelEquiv k hk).symm
            (radialBoundaryPortSlot hk port), 1) :
            RadialTileDart k)) := by
  let e := radialTileVertexLabelEquiv k hk
  have h := FirstReturnOnEmbedding.trans
    (radialTileFacePermutation k hk)
    (radialTileInBlueReturnSlot k hk)
    (radialBoundaryNext k)
    (fun slot : RadialTileSlot k =>
      (Sum.inl (e.symm slot, 1) : RadialTileDart k))
    (radialBoundaryPortSlot hk)
    (by
      intro a b hab
      exact e.symm.injective ((Prod.mk.inj (Sum.inl.inj hab)).1))
    (faceToIncomingSlots k hk)
    (radialBoundaryPort_firstReturn k hk)
  exact h

end Undec.Core.Holant.Problem
