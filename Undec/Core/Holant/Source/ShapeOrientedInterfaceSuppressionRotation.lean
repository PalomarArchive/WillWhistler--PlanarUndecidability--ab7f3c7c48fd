module

public import Undec.Core.Holant.Source.DisplayedTwoCycleInterfaceOrigin
public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppressionRotation
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceCarrier
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceOutside

/-!
# Rotation origin of the completely suppressed oriented interface

This module composes three independently audited facts:

1. complete displayed-family suppression preserves ambient left-step
   origins;
2. every final survivor is outside the mapped orientation-trace support;
3. the recursively constructed suppression/output point equivalence has
   the same initial flag origin on both sides.

The result identifies the initial preparation-code origin of a final
suppression rotation step with the ordinary summed host/gadget rotation
step.  It is one half of the final left-generator correspondence.

The canonical rotation of the folded output is deliberately absent.  Its
matching origin equation belongs to a separate code-fold module.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Viewed in the original host/gadget carrier, a final suppression
left-step is exactly the ordinary summed input-rotation step. -/
theorem orientedInterfaceSuppression_inclusion_left
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (survivor :
      (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).Carrier) :
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).inclusion
        ((orientedInterfaceSuppressionResult
          host hhost removed gadget hgadget
          hinterface).system.left survivor) =
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).left
        ((orientedInterfaceSuppressionResult
          host hhost removed gadget hgadget
          hinterface).inclusion survivor) := by
  have hsuppression :=
    PermutationSystem.DisplayedTwoCycleFamily.suppressAll_inclusion_left
      (host.arity removed)
      (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfaceTwoCycleFamily
        host hhost removed gadget hgadget
        hinterface)
      survivor
  have houtside :=
    orientedInterfaceSuppression_inclusion_ne_interface
      host hhost removed gadget hgadget
      hinterface survivor
  have htrace :=
    orientedInterfaceIntermediateSystem_left_of_outside
      host hhost removed gadget hgadget
      hinterface
      ((orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).inclusion survivor)
      houtside
  exact hsuppression.trans htrace

/-- Under the explicit final point equivalence, the preparation-code
origin of a suppression left-step is the summed host/gadget rotation of
the original survivor origin. -/
theorem
    orientedInterfaceSuppressionPointEquiv_left_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (survivor :
      (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).Carrier) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).closeFlagEmbedding
        (host.arity removed)
        (orientedInterfaceSuppressionPointEquiv
          host hhost removed gadget hgadget
          hinterface
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).system.left survivor)) =
      finSumFinEquiv
        ((PermutationSystem.sum
          (canonicalComponentSystem host hhost)
          (canonicalComponentSystem
            gadget hgadget)).left
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).inclusion survivor)) := by
  have horigin :=
    PermutationSystem.DisplayedTwoCycleFamily.InterfaceCarrierCorrespondence.closePointEquiv_origin
      (host.arity removed)
      (orientedInterfaceCarrierCorrespondence
        host hhost removed gadget hgadget
        hinterface)
      ((orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).system.left survivor)
  change
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).closeFlagEmbedding
        (host.arity removed)
        (orientedInterfaceSuppressionPointEquiv
          host hhost removed gadget hgadget
          hinterface
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).system.left survivor)) =
      finSumFinEquiv
        ((orientedInterfaceSuppressionResult
          host hhost removed gadget hgadget
          hinterface).inclusion
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).system.left survivor))
    at horigin
  rw [
    orientedInterfaceSuppression_inclusion_left
      host hhost removed gadget hgadget
      hinterface survivor
  ] at horigin
  exact horigin

end ShapeCode

end Undec.Core.Holant.Source
