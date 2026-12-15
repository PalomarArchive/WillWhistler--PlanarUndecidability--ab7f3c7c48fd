module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionRotation

/-!
# Face steps of the fixed-palette dart expansion

A face step crosses an incidence edge and rotates at its other end.
Two face steps return to the same bipartite side. On left darts, the
tail ports follow the source vertex rotation; the interaction and head
ports alternate along the source's face cycles.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open scoped Classical

noncomputable def dartExpansionFace (input : PlanarPottsInput) :
    Equiv.Perm (Dart (dartExpansionCode input)) :=
  facePerm (dartExpansionCode input) (dartExpansionRotation input)

theorem dartExpansionFace_left (input : PlanarPottsInput)
    (edge : Fin (dartExpansionCode input).edgeCount) :
    dartExpansionFace input (edge, false) =
      dartExpansionRotation input (edge, true) := rfl

theorem dartExpansionFace_right (input : PlanarPottsInput)
    (edge : Fin (dartExpansionCode input).edgeCount) :
    dartExpansionFace input (edge, true) =
      dartExpansionRotation input (edge, false) := rfl

theorem dartExpansionFace_tail_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (tailEdge _ dart, false) =
      (headEdge _ dart, true) := by
  exact (dartExpansionFace_left input (tailEdge _ dart)).trans
    (dartExpansionRotation_tail_right input dart)

theorem dartExpansionFace_interaction_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (interactionEdge _ dart, false) =
      (interactionEdge _ (input.val.pairing dart), true) := by
  exact (dartExpansionFace_left input (interactionEdge _ dart)).trans
    (dartExpansionRotation_interaction_right input dart)

theorem dartExpansionFace_head_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (headEdge _ dart, false) =
      (tailEdge _ dart, true) := by
  exact (dartExpansionFace_left input (headEdge _ dart)).trans
    (dartExpansionRotation_head_right input dart)

theorem dartExpansionFace_tail_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (tailEdge _ dart, true) =
      (interactionEdge _ dart, false) := by
  exact (dartExpansionFace_right input (tailEdge _ dart)).trans
    (dartExpansionRotation_tail_left input dart)

theorem dartExpansionFace_interaction_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (interactionEdge _ dart, true) =
      (headEdge _
        ((input.val.rotationPermutation input.property.1).symm dart),
        false) := by
  exact (dartExpansionFace_right input (interactionEdge _ dart)).trans
    (dartExpansionRotation_interaction_left input dart)

theorem dartExpansionFace_head_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionFace input (headEdge _ dart, true) =
      (tailEdge _
        (input.val.rotationPermutation input.property.1 dart), false) := by
  exact (dartExpansionFace_right input (headEdge _ dart)).trans
    (dartExpansionRotation_head_left input dart)

theorem dartExpansionFace_two_tail
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartExpansionFace input ^ 2) (tailEdge _ dart, false) =
      (tailEdge _
        (input.val.rotationPermutation input.property.1 dart), false) := by
  change dartExpansionFace input
    (dartExpansionFace input (tailEdge _ dart, false)) = _
  exact (congrArg (dartExpansionFace input)
    (dartExpansionFace_tail_left input dart)).trans
      (dartExpansionFace_head_right input dart)

theorem dartExpansionFace_two_interaction
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartExpansionFace input ^ 2) (interactionEdge _ dart, false) =
      (headEdge _
        ((input.val.rotationPermutation input.property.1).symm
          (input.val.pairing dart)), false) := by
  change dartExpansionFace input
    (dartExpansionFace input (interactionEdge _ dart, false)) = _
  exact (congrArg (dartExpansionFace input)
    (dartExpansionFace_interaction_left input dart)).trans
      (dartExpansionFace_interaction_right input
        (input.val.pairing dart))

theorem dartExpansionFace_two_head
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartExpansionFace input ^ 2) (headEdge _ dart, false) =
      (interactionEdge _ dart, false) := by
  change dartExpansionFace input
    (dartExpansionFace input (headEdge _ dart, false)) = _
  exact (congrArg (dartExpansionFace input)
    (dartExpansionFace_head_left input dart)).trans
      (dartExpansionFace_tail_right input dart)

end Undec.Core.Holant.Problem.Potts
