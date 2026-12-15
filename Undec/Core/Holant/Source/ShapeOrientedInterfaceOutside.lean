module

public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppressionCarrier
public import Undec.Core.Holant.Source.PermutationTraceOutsideRange
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSuppression

/-!
# Rotation outside the oriented shape interface

The mapped orientation trace is supported exactly on the selected host
ports and gadget boundary flags.  This module proves two complementary
facts:

* away from that embedded interface, the trace leaves the ambient summed
  left generator unchanged;
* every point surviving complete interface suppression lies away from that
  same embedded interface.

Together these facts isolate the only support calculation needed later to
identify the final suppression rotation.  No code-fold rotation, pairing,
component, Euler, genus, planarity, or dichotomy theorem is proved here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The complete mapped orientation trace leaves an ambient left-generator
step unchanged when its starting point is outside the displayed interface
range. -/
theorem orientedInterfaceIntermediateSystem_left_of_outside
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (point :
      Fin host.flagCount ⊕
        Fin gadget.flagCount)
    (houtside :
      ∀ interfacePoint,
        point ≠
          orientedInterfaceFlagEmbedding
            host hhost removed gadget hgadget
            hinterface interfacePoint) :
    (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface).left point =
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).left point := by
  let interfaceSystem :
      PermutationSystem
        (Fin (host.arity removed) ⊕
          Fin (host.arity removed)) :=
    { left :=
        Permutation.separateInterfaceRotation
          (host.arity removed)
      right := 1 }
  have htrace :=
    PermutationSystem.applySwapTrace_map_left_apply_of_outside
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface)
      (PermutationSystem.orientedCutSwapTrace
        (host.arity removed))
      interfaceSystem
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget))
      (orientedInterfaceFlagEmbedding_rotation_semiconj
        host hhost removed gadget hgadget
        hinterface)
      point houtside
  simpa only [
    orientedInterfaceIntermediateSystem,
    orientedInterfaceSwapTrace,
    PermutationSystem.embeddedOrientedCutSwapTrace
  ] using htrace

/-- Every final suppression survivor lies outside the original selected
host-port/gadget-boundary interface range. -/
theorem orientedInterfaceSuppression_inclusion_ne_interface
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
        hinterface).Carrier)
    (interfacePoint :
      Fin (host.arity removed) ⊕
        Fin (host.arity removed)) :
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).inclusion survivor ≠
      orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface interfacePoint := by
  let reflectedPoint :=
    (reflectedInterfaceIndexEquiv
      (host.arity removed)).symm
      interfacePoint
  have havoids :=
    PermutationSystem.DisplayedTwoCycleFamily.suppressAll_inclusion_ne
      (host.arity removed)
      (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfaceTwoCycleFamily
        host hhost removed gadget hgadget
        hinterface)
      survivor reflectedPoint
  intro hequal
  apply havoids
  change
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).inclusion survivor =
      orientedInterfacePairEmbedding
        host hhost removed gadget hgadget
        hinterface reflectedPoint
  calc
    _ =
        orientedInterfaceFlagEmbedding
          host hhost removed gadget hgadget
          hinterface interfacePoint :=
      hequal
    _ =
        orientedInterfacePairEmbedding
          host hhost removed gadget hgadget
          hinterface reflectedPoint := by
      simp only [
        orientedInterfacePairEmbedding,
        reflectedPoint,
        Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply,
        Equiv.apply_symm_apply
      ]

end ShapeCode

end Undec.Core.Holant.Source
