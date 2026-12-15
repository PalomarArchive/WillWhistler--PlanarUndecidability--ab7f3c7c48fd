module

public import Undec.Core.Holant.Diagram.CodeGlueFoldFlagEmbedding
public import Undec.Core.Holant.Source.DisplayedTwoCycleInterfaceCarrier

/-!
# Common flag origins for suppression and interface closure

The final suppression carrier and the final folded-code carrier were
identified recursively in `DisplayedTwoCycleInterfaceCarrier`.  This module
proves the defining audit equation for that equivalence: embedding either
final point back into its initial carrier gives corresponding initial
points under the original carrier equivalence.

No permutation, component, Euler, genus, source, or planarity statement is
made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace PermutationSystem.DisplayedTwoCycleFamily

universe u

namespace InterfaceCarrierCorrespondence

/-- One matched suppression/gluing step preserves the initial origin of
every surviving point. -/
@[simp]
theorem stepPointEquiv_origin
    {α : Type u}
    {system : PermutationSystem α}
    [Fintype α] [DecidableEq α]
    {outerBoundaryCount n : ℕ}
    {family :
      DisplayedTwoCycleFamily
        system (n + 1)}
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)}
    (correspondence :
      InterfaceCarrierCorrespondence
        family input)
    (point :
      Permutation.PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n))) :
    input.stepFlagEmbedding
        (correspondence.stepPointEquiv point) =
      correspondence.pointEquiv point.val := by
  rw [
    ShapeCode.InterfaceCode.stepFlagEmbedding_apply
  ]
  change
    ((input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm
      ((input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex)
        (correspondence.lastSurvivorEquiv
          point))).val =
      correspondence.pointEquiv point.val
  rw [Equiv.symm_apply_apply]
  exact
    Permutation.pairSurvivorEquivOfImages_val
      correspondence.pointEquiv
      (family.first (Fin.last n))
      (family.second (Fin.last n))
      (input.code.boundaryFlag
        input.leftLastIndex)
      (input.code.boundaryFlag
        input.rightLastIndex)
      _ _ point

/-- The suppression inclusion and the code-fold flag-origin embedding agree
under the initial carrier equivalence. -/
theorem closePointEquiv_origin :
    (pairCount : ℕ) →
    {α : Type u} →
    {system : PermutationSystem α} →
    [Fintype α] →
    [DecidableEq α] →
    {outerBoundaryCount : ℕ} →
    {family :
      DisplayedTwoCycleFamily
        system pairCount} →
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount} →
    (correspondence :
      InterfaceCarrierCorrespondence
        family input) →
    ∀ point :
        (family.suppressAll
          pairCount).Carrier,
      input.closeFlagEmbedding pairCount
          (correspondence.closePointEquiv
            pairCount point) =
        correspondence.pointEquiv
          ((family.suppressAll
            pairCount).inclusion point)
  | 0, _α, _system, _, _, _outer,
      _family, _input, _correspondence,
      _point =>
      rfl
  | n + 1, _α, _system, _, _, _outer,
      family, input, correspondence,
      point => by
      change
        (family.dropLast.suppressAll n).Carrier
          at point
      rw [
        ShapeCode.InterfaceCode.closeFlagEmbedding_succ
      ]
      simp only [closePointEquiv]
      have htail :
          input.step.closeFlagEmbedding n
              (correspondence.step.closePointEquiv
                n point) =
            correspondence.step.pointEquiv
              ((family.dropLast.suppressAll
                n).inclusion point) :=
        closePointEquiv_origin
          n correspondence.step point
      calc
        input.stepFlagEmbedding
            (input.step.closeFlagEmbedding n
              (correspondence.step.closePointEquiv
                n point)) =
          input.stepFlagEmbedding
            (correspondence.step.pointEquiv
              ((family.dropLast.suppressAll
                n).inclusion point)) :=
          congrArg input.stepFlagEmbedding htail
        _ =
          correspondence.pointEquiv
            ((family.suppressAll
              (n + 1)).inclusion point) := by
          change
            input.stepFlagEmbedding
                (correspondence.stepPointEquiv
                  ((family.dropLast.suppressAll
                    n).inclusion point)) =
              correspondence.pointEquiv
                (((family.dropLast.suppressAll
                  n).inclusion point).val)
          exact correspondence.stepPointEquiv_origin
            ((family.dropLast.suppressAll
              n).inclusion point)

end InterfaceCarrierCorrespondence

end PermutationSystem.DisplayedTwoCycleFamily

end Undec.Core.Holant.Source
