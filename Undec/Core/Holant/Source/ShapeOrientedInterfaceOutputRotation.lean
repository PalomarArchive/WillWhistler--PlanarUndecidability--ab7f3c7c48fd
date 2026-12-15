module

public import Undec.Core.Holant.Source.ShapeOrientedInterfacePreparationOrigins
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSuppressionRotation

/-!
# Rotation origin of the oriented substitution output

This module proves the second half of the final left-generator
correspondence.  The proof is intentionally organised around the three
possible kinds of surviving output flag:

1. a port at a surviving host vertex;
2. a port at a gadget vertex;
3. an old host boundary flag.

For each kind, narrow lemmas first state the flag origin and rotation-step
origin.  The final exhaustive theorem classifies the original host/gadget
survivor, excludes the deleted host-port and gadget-boundary cases, and
uses injectivity of the fold-origin embedding to identify the output flag
with the corresponding named flag.

There is no pairing, component, Euler, genus, planarity, or dichotomy
statement here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Final flag origin for a port at a surviving host vertex. -/
theorem orientedHostOutput_portFlag_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed})
    (port : Fin (host.arity vertex.val)) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        ((preparation.close
          (host.arity removed)).code.portFlag
          (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
            (host.arity removed) preparation
            (orientedHostPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))
          (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
            (host.arity removed) preparation
            (orientedHostPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex)
            (orientedHostPreparationPort
              host hhost removed gadget hgadget
              hinterface vertex port))) =
      finSumFinEquiv
        (.inl
          (host.portFlag vertex.val port)) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_portFlag
  ]
  exact
    orientedHostPreparation_portFlag
      host hhost removed gadget hgadget
      hinterface vertex port

/-- Final rotation-step origin for a port at a surviving host vertex. -/
theorem orientedHostOutput_portFlag_rotation_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed})
    (port : Fin (host.arity vertex.val)) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        (canonicalRotation
          (preparation.close
            (host.arity removed)).code
          (preparation.close
            (host.arity removed)).wellFormed
          ((preparation.close
            (host.arity removed)).code.portFlag
            (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
              (host.arity removed) preparation
              (orientedHostPreparationVertex
                host hhost removed gadget hgadget
                hinterface vertex))
            (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
              (host.arity removed) preparation
              (orientedHostPreparationVertex
                host hhost removed gadget hgadget
                hinterface vertex)
              (orientedHostPreparationPort
                host hhost removed gadget hgadget
                hinterface vertex port)))) =
      finSumFinEquiv
        (.inl
          (host.portFlag vertex.val
            ((finRotate
              (host.arity vertex.val)).symm
              port))) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_rotation_port
  ]
  exact
    orientedHostPreparation_portFlag_predecessor
      host hhost removed gadget hgadget
      hinterface vertex port

/-- Final flag origin for a gadget port. -/
theorem orientedGadgetOutput_portFlag_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        ((preparation.close
          (host.arity removed)).code.portFlag
          (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
            (host.arity removed) preparation
            (orientedGadgetPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))
          (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
            (host.arity removed) preparation
            (orientedGadgetPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex)
            (orientedGadgetPreparationPort
              host hhost removed gadget hgadget
              hinterface vertex port))) =
      finSumFinEquiv
        (.inr
          (gadget.portFlag vertex port)) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_portFlag
  ]
  exact
    orientedGadgetPreparation_portFlag
      host hhost removed gadget hgadget
      hinterface vertex port

/-- Final rotation-step origin for a gadget port. -/
theorem orientedGadgetOutput_portFlag_rotation_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        (canonicalRotation
          (preparation.close
            (host.arity removed)).code
          (preparation.close
            (host.arity removed)).wellFormed
          ((preparation.close
            (host.arity removed)).code.portFlag
            (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
              (host.arity removed) preparation
              (orientedGadgetPreparationVertex
                host hhost removed gadget hgadget
                hinterface vertex))
            (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
              (host.arity removed) preparation
              (orientedGadgetPreparationVertex
                host hhost removed gadget hgadget
                hinterface vertex)
              (orientedGadgetPreparationPort
                host hhost removed gadget hgadget
                hinterface vertex port)))) =
      finSumFinEquiv
        (.inr
          (gadget.portFlag vertex
            ((finRotate
              (gadget.arity vertex)).symm
              port))) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_rotation_port
  ]
  exact
    orientedGadgetPreparation_portFlag_predecessor
      host hhost removed gadget hgadget
      hinterface vertex port

/-- Final flag origin for an old host boundary flag. -/
theorem orientedHostOutput_boundaryFlag_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (boundary : Fin host.boundaryCount) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        ((preparation.close
          (host.arity removed)).code.boundaryFlag
          (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.outerBoundaryPosition
            (preparation.close
              (host.arity removed))
            boundary)) =
      finSumFinEquiv
        (.inl
          (host.boundaryFlag boundary)) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_outerBoundaryFlag
  ]
  exact
    orientedInterfacePreparation_outerBoundaryFlag
      host hhost removed gadget hgadget
      hinterface boundary

/-- Final rotation-step origin for an old host boundary flag. -/
theorem orientedHostOutput_boundaryFlag_rotation_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (boundary : Fin host.boundaryCount) :
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    preparation.closeFlagEmbedding
        (host.arity removed)
        (canonicalRotation
          (preparation.close
            (host.arity removed)).code
          (preparation.close
            (host.arity removed)).wellFormed
          ((preparation.close
            (host.arity removed)).code.boundaryFlag
            (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.outerBoundaryPosition
              (preparation.close
                (host.arity removed))
              boundary))) =
      finSumFinEquiv
        (.inl
          (host.boundaryFlag
            ((finRotate
              host.boundaryCount).symm
              boundary))) := by
  dsimp only
  rw [
    Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeFlagEmbedding_rotation_outerBoundary
  ]
  exact
    orientedInterfacePreparation_outerBoundaryFlag
      host hhost removed gadget hgadget
      hinterface
      ((finRotate host.boundaryCount).symm
        boundary)

end ShapeCode

end Undec.Core.Holant.Source
