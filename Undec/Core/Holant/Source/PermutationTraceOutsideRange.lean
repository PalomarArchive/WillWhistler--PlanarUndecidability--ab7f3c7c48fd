module

public import Undec.Core.Holant.Source.PermutationTraceEmbedding

/-!
# Embedded swap traces outside their displayed range

A mapped swap trace changes generators only through transpositions whose
endpoints lie in the embedding range.  If the original left generators are
semiconjugate along that embedding, the target left generator preserves the
complement of the range.  Consequently the complete mapped trace leaves
every left-generator step based outside the displayed range unchanged.

The theorem permits both left- and right-generator instructions.  Right
instructions are harmless by definition; left instructions fix the
off-range image point.

There is no orbit, component, Euler, map, shape, genus, or planarity
statement here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace PermutationSystem

variable {α β : Type*}

/-- A target permutation semiconjugate to a source permutation carries
points outside an embedding range to points outside that range. -/
theorem left_image_ne_range_of_semiconj
    (embedding : α ↪ β)
    (source : PermutationSystem α)
    (target : PermutationSystem β)
    (hsemiconj :
      Function.Semiconj
        embedding source.left target.left)
    (point : β)
    (houtside :
      ∀ sourcePoint, point ≠ embedding sourcePoint)
    (sourcePoint : α) :
    target.left point ≠
      embedding sourcePoint := by
  intro hequal
  let predecessor :=
    source.left.symm sourcePoint
  have hpredecessor :
      embedding sourcePoint =
        target.left (embedding predecessor) := by
    simpa [predecessor] using
      hsemiconj predecessor
  have hpoint :
      point = embedding predecessor :=
    target.left.injective
      (hequal.trans hpredecessor)
  exact houtside predecessor hpoint

/-- A complete trace mapped through an embedding leaves the target left
generator unchanged on points outside the embedding range. -/
theorem applySwapTrace_map_left_apply_of_outside
    [DecidableEq α] [DecidableEq β]
    (embedding : α ↪ β)
    (instructions :
      List (SwapInstruction α))
    (source : PermutationSystem α)
    (target : PermutationSystem β)
    (hsemiconj :
      Function.Semiconj
        embedding source.left target.left)
    (point : β)
    (houtside :
      ∀ sourcePoint, point ≠ embedding sourcePoint) :
    (applySwapTrace
        (mapSwapTrace embedding instructions)
        target).left point =
      target.left point := by
  induction instructions generalizing
      source target with
  | nil =>
      rfl
  | cons instruction remaining
      inductionHypothesis =>
      let mapped :=
        instruction.map embedding
      let nextSource :=
        applySwapInstruction instruction source
      let nextTarget :=
        applySwapInstruction mapped target
      have hnextSemiconj :
          Function.Semiconj
            embedding nextSource.left
              nextTarget.left :=
        applySwapInstruction_left_semiconj
          embedding instruction source target
          hsemiconj
      have htail :
          (applySwapTrace
              (mapSwapTrace embedding remaining)
              nextTarget).left point =
            nextTarget.left point :=
        inductionHypothesis
          nextSource nextTarget
          hnextSemiconj
      calc
        (applySwapTrace
            (mapSwapTrace embedding
              (instruction :: remaining))
            target).left point =
          (applySwapTrace
            (mapSwapTrace embedding remaining)
            nextTarget).left point :=
          rfl
        _ = nextTarget.left point :=
          htail
        _ = target.left point := by
          cases instruction with
          | mk side first second =>
              cases side with
              | left =>
                  simp only [
                    nextTarget,
                    mapped,
                    applySwapInstruction,
                    SwapInstruction.map,
                    swapLeft_left,
                    Equiv.Perm.mul_apply
                  ]
                  rw [
                    Equiv.swap_apply_of_ne_of_ne
                      (left_image_ne_range_of_semiconj
                        embedding source target
                        hsemiconj point houtside first)
                      (left_image_ne_range_of_semiconj
                        embedding source target
                        hsemiconj point houtside second)
                  ]
              | right =>
                  rfl

end PermutationSystem

end Undec.Core.Holant.Source
