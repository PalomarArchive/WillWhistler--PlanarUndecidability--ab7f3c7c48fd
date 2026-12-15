module

public import Undec.Core.Holant.Source.DisplayedTwoCycleInterfaceCarrier

/-!
# Pairing correspondence through a canonical interface fold

This module adds one field to the carrier correspondence: the initial point
equivalence must intertwine the two edge-pairing permutations.  Naturality
of pairing splice and the one-step dependent gluing theorem show that this
field survives every matched pair deletion.

Iteration yields the right-generator commutation law between the final
suppression system and the final folded code.  Rotation is deliberately
absent; it is the remaining independent generator proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace PermutationSystem.DisplayedTwoCycleFamily

universe u

variable {α : Type u}
variable {system : PermutationSystem α}
variable {outerBoundaryCount pairCount : ℕ}

/-- A carrier correspondence which also intertwines the current pairing
permutations. -/
structure InterfacePairingCorrespondence
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount)
    extends
      InterfaceCarrierCorrespondence
        family input where
  right_commutes :
    ∀ point,
      toInterfaceCarrierCorrespondence.pointEquiv
          (system.right point) =
        HalfEdge.pairingPermutation
            (input.code.structuralDiagram
              input.wellFormed)
          (toInterfaceCarrierCorrespondence.pointEquiv
            point)

namespace InterfacePairingCorrespondence

/-- One matched pair deletion preserves the pairing correspondence. -/
noncomputable def step
    {n : ℕ}
    {family :
      DisplayedTwoCycleFamily
        system (n + 1)}
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)}
    (correspondence :
      InterfacePairingCorrespondence
        family input)
    [Fintype α] [DecidableEq α] :
    InterfacePairingCorrespondence
      family.dropLast input.step where
  toInterfaceCarrierCorrespondence :=
    correspondence.toInterfaceCarrierCorrespondence.step
  right_commutes := by
    intro survivor
    let carrier :=
      correspondence.toInterfaceCarrierCorrespondence
    let last := Fin.last n
    let first := family.first last
    let second := family.second last
    let firstFlag :=
      input.code.boundaryFlag
        input.leftLastIndex
    let secondFlag :=
      input.code.boundaryFlag
        input.rightLastIndex
    let sourceDistinct :=
      (family.displayedTwoCycle
        last).distinct
    have hfirst :
        carrier.pointEquiv first =
          firstFlag := by
      simpa only [
        first,
        firstFlag,
        last,
        InterfaceCarrierCorrespondence.leftInterfacePosition_last
      ] using
        carrier.first_eq last
    have hsecond :
        carrier.pointEquiv second =
          secondFlag := by
      simpa only [
        second,
        secondFlag,
        last,
        InterfaceCarrierCorrespondence.rightInterfacePosition_last
      ] using
        carrier.second_eq last
    have hsplice :
        carrier.lastSurvivorEquiv
            (Permutation.splicePairing
              system.right
              first second sourceDistinct
              survivor) =
          Permutation.splicePairing
            (HalfEdge.pairingPermutation
              (input.code.structuralDiagram
                input.wellFormed))
            firstFlag secondFlag
            (input.code.selectedBoundaryFlags_ne
              input.wellFormed
              input.leftLastIndex
              input.rightLastIndex
              input.leftLastIndex_ne_rightLastIndex)
            (carrier.lastSurvivorEquiv
              survivor) := by
      simpa only [
        InterfaceCarrierCorrespondence.lastSurvivorEquiv,
        first,
        second,
        firstFlag,
        secondFlag,
        last
      ] using
        (Permutation.pairSurvivorEquivOfImages_intertwines_splicePairing
          carrier.pointEquiv
          system.right
          (HalfEdge.pairingPermutation
            (input.code.structuralDiagram
              input.wellFormed))
          first second
          firstFlag secondFlag
          sourceDistinct
          hfirst hsecond
          correspondence.right_commutes
          survivor)
    change
      input.code.survivingFlagEquiv
          input.wellFormed
          input.leftLastIndex
          input.rightLastIndex
          input.leftLastIndex_ne_rightLastIndex
          (carrier.lastSurvivorEquiv
            (Permutation.splicePairing
              system.right
              first second sourceDistinct
              survivor)) =
        HalfEdge.pairingPermutation
            (input.step.code.structuralDiagram
              input.step.wellFormed)
          (input.code.survivingFlagEquiv
            input.wellFormed
            input.leftLastIndex
            input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex
            (carrier.lastSurvivorEquiv
              survivor))
    rw [hsplice]
    exact
      (ShapeCode.gluePair_pairing_intertwines_splice
        input.code input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        (carrier.lastSurvivorEquiv
          survivor)).symm

/-- The recursively constructed final point equivalence intertwines the
final suppression pairing with the pairing of the completely folded
code. -/
theorem closePointEquiv_right_commutes :
    (pairCount : ℕ) →
    {α : Type u} →
    {system : PermutationSystem α} →
    [Fintype α] →
    [DecidableEq α] →
    {family :
      DisplayedTwoCycleFamily
        system pairCount} →
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount} →
    (correspondence :
      InterfacePairingCorrespondence
        family input) →
    ∀ point :
        (family.suppressAll
          pairCount).Carrier,
      InterfaceCarrierCorrespondence.closePointEquiv
          pairCount
          correspondence.toInterfaceCarrierCorrespondence
          ((family.suppressAll
            pairCount).system.right point) =
        HalfEdge.pairingPermutation
            ((input.close pairCount).code.structuralDiagram
              (input.close pairCount).wellFormed)
          (InterfaceCarrierCorrespondence.closePointEquiv
            pairCount
            correspondence.toInterfaceCarrierCorrespondence
            point)
  | 0, _α, _system, _, _, _family,
      _input, correspondence, point =>
      correspondence.right_commutes point
  | n + 1, _α, _system, _, _, _family,
      _input, correspondence, point =>
      closePointEquiv_right_commutes
        n correspondence.step point

end InterfacePairingCorrespondence

end PermutationSystem.DisplayedTwoCycleFamily

end Undec.Core.Holant.Source
