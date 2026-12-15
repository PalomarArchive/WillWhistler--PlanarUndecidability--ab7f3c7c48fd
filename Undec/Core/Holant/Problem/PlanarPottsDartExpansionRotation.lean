module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionIncidence
public import Undec.Core.Holant.Bridge.ChallengeVertex

/-!
# Rotation of the fixed-palette dart expansion

The canonical rotation of the ordered-port code is the embedding
certificate used for its plane-map calculation. We record its local
actions on the three left port types and the two right row types.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open scoped Classical

noncomputable def dartExpansionRotation (input : PlanarPottsInput) :
    Equiv.Perm (Dart (dartExpansionCode input)) :=
  canonicalRotation (dartExpansionCode input)
    (dartExpansionCode_left_count_one input)
    (dartExpansionCode_right_count_one input)

theorem dartExpansionRotation_matches (input : PlanarPottsInput) :
    RotationMatches (dartExpansionCode input)
      (dartExpansionRotation input) :=
  canonicalRotation_matches (dartExpansionCode input)
    (dartExpansionCode_left_count_one input)
    (dartExpansionCode_right_count_one input)

private theorem dartLeftRow_mem_left (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartLeftRow input dart ∈ (dartExpansionCode input).left := by
  change dartLeftRow input dart ∈ List.ofFn (dartLeftRow input)
  exact List.mem_ofFn.mpr ⟨dart, rfl⟩

private theorem rotationIdentityRow_mem_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    rotationIdentityRow input.val dart ∈
      (dartExpansionCode input).right := by
  change rotationIdentityRow input.val dart ∈
    List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)
  exact List.mem_append.mpr
    (Or.inl (List.mem_ofFn.mpr ⟨dart, rfl⟩))

private theorem pairedInteractionRow_mem_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (hmem : dart ∈ edgeRepresentatives input.val) :
    pairedInteractionRow input.val dart ∈
      (dartExpansionCode input).right := by
  change pairedInteractionRow input.val dart ∈
    List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)
  exact List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨dart, hmem, rfl⟩))

theorem dartExpansionRotation_leftRow
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (port : Fin (dartLeftRow input dart).ports.length) :
    dartExpansionRotation input
        ((dartLeftRow input dart).ports.get port, false) =
      ((dartLeftRow input dart).nextPort port, false) :=
  (dartExpansionRotation_matches input).1 _
    (dartLeftRow_mem_left input dart) port

theorem dartExpansionRotation_rotationIdentityRow
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (port : Fin (rotationIdentityRow input.val dart).ports.length) :
    dartExpansionRotation input
        ((rotationIdentityRow input.val dart).ports.get port, true) =
      ((rotationIdentityRow input.val dart).nextPort port, true) :=
  (dartExpansionRotation_matches input).2 _
    (rotationIdentityRow_mem_right input dart) port

theorem dartExpansionRotation_pairedInteractionRow
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (hmem : dart ∈ edgeRepresentatives input.val)
    (port : Fin (pairedInteractionRow input.val dart).ports.length) :
    dartExpansionRotation input
        ((pairedInteractionRow input.val dart).ports.get port, true) =
      ((pairedInteractionRow input.val dart).nextPort port, true) :=
  (dartExpansionRotation_matches input).2 _
    (pairedInteractionRow_mem_right input dart hmem) port

@[simp] theorem dartLeftRow_next_zero
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartLeftRow input dart).nextPort
        ⟨0, by simp [dartLeftRow]⟩ =
      interactionEdge input.val.dartCount dart := by
  norm_num [Row.nextPort, dartLeftRow]

@[simp] theorem dartLeftRow_next_one
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartLeftRow input dart).nextPort
        ⟨1, by simp [dartLeftRow]⟩ =
      headEdge input.val.dartCount
        ((input.val.rotationPermutation input.property.1).symm dart) := by
  norm_num [Row.nextPort, dartLeftRow]

@[simp] theorem dartLeftRow_next_two
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartLeftRow input dart).nextPort
        ⟨2, by simp [dartLeftRow]⟩ =
      tailEdge input.val.dartCount dart := by
  norm_num [Row.nextPort, dartLeftRow]

@[simp] theorem rotationIdentityRow_next_zero
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (rotationIdentityRow input.val dart).nextPort
        ⟨0, by simp [rotationIdentityRow]⟩ =
      headEdge input.val.dartCount dart := by
  norm_num [Row.nextPort, rotationIdentityRow]

@[simp] theorem rotationIdentityRow_next_one
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (rotationIdentityRow input.val dart).nextPort
        ⟨1, by simp [rotationIdentityRow]⟩ =
      tailEdge input.val.dartCount dart := by
  norm_num [Row.nextPort, rotationIdentityRow]

@[simp] theorem pairedInteractionRow_next_zero
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (pairedInteractionRow input.val dart).nextPort
        ⟨0, by simp [pairedInteractionRow]⟩ =
      interactionEdge input.val.dartCount
        (input.val.pairing dart) := by
  norm_num [Row.nextPort, pairedInteractionRow]

@[simp] theorem pairedInteractionRow_next_one
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (pairedInteractionRow input.val dart).nextPort
        ⟨1, by simp [pairedInteractionRow]⟩ =
      interactionEdge input.val.dartCount dart := by
  norm_num [Row.nextPort, pairedInteractionRow]

theorem dartExpansionRotation_tail_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (tailEdge _ dart, false) =
      (interactionEdge _ dart, false) := by
  simpa [dartLeftRow, Row.nextPort] using
    (dartExpansionRotation_leftRow input dart
      ⟨0, by simp [dartLeftRow]⟩)

theorem dartExpansionRotation_interaction_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (interactionEdge _ dart, false) =
      (headEdge _
        ((input.val.rotationPermutation input.property.1).symm dart),
        false) := by
  simpa [dartLeftRow, Row.nextPort] using
    (dartExpansionRotation_leftRow input dart
      ⟨1, by simp [dartLeftRow]⟩)

theorem dartExpansionRotation_head_left
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (headEdge _ dart, false) =
      (tailEdge _
        (input.val.rotationPermutation input.property.1 dart),
        false) := by
  let rotation := input.val.rotationPermutation input.property.1
  have h := dartExpansionRotation_leftRow input (rotation dart)
    ⟨2, by simp [dartLeftRow]⟩
  have hprev :
      (input.val.rotationPermutation input.property.1).symm
        (rotation dart) = dart :=
    Equiv.symm_apply_apply _ _
  norm_num [dartLeftRow, Row.nextPort] at h
  rw [hprev] at h
  exact h

theorem dartExpansionRotation_tail_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (tailEdge _ dart, true) =
      (headEdge _ dart, true) := by
  simpa [rotationIdentityRow, Row.nextPort] using
    (dartExpansionRotation_rotationIdentityRow input dart
      ⟨0, by simp [rotationIdentityRow]⟩)

theorem dartExpansionRotation_head_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (headEdge _ dart, true) =
      (tailEdge _ dart, true) := by
  simpa [rotationIdentityRow, Row.nextPort] using
    (dartExpansionRotation_rotationIdentityRow input dart
      ⟨1, by simp [rotationIdentityRow]⟩)

theorem dartExpansionRotation_interaction_right_representative
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (hmem : dart ∈ edgeRepresentatives input.val) :
    dartExpansionRotation input (interactionEdge _ dart, true) =
      (interactionEdge _ (input.val.pairing dart), true) := by
  simpa [pairedInteractionRow, Row.nextPort] using
    (dartExpansionRotation_pairedInteractionRow input dart hmem
      ⟨0, by simp [pairedInteractionRow]⟩)

theorem dartExpansionRotation_interaction_right_pair
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (hmem : dart ∈ edgeRepresentatives input.val) :
    dartExpansionRotation input
        (interactionEdge _ (input.val.pairing dart), true) =
      (interactionEdge _ dart, true) := by
  simpa [pairedInteractionRow, Row.nextPort] using
    (dartExpansionRotation_pairedInteractionRow input dart hmem
      ⟨1, by simp [pairedInteractionRow]⟩)

theorem dartExpansionRotation_interaction_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartExpansionRotation input (interactionEdge _ dart, true) =
      (interactionEdge _ (input.val.pairing dart), true) := by
  rcases dart_or_pair_mem_edgeRepresentatives input dart with
    hmem | hmem
  · exact dartExpansionRotation_interaction_right_representative
      input dart hmem
  · simpa only [input.property.1.2.1 dart] using
      dartExpansionRotation_interaction_right_pair
        input (input.val.pairing dart) hmem

end Undec.Core.Holant.Problem.Potts
