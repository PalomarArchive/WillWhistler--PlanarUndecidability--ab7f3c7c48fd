module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionPortOrigins
public import Undec.Core.Holant.Diagram.CodeSubstitutionInterfaceOrigin

/-!
# Physical edges in reversed-boundary substitution

Untouched host edges and internal gadget edges survive the complete
interface fold exactly. Cross edges from the matched interface are
handled by `InterfaceCode.close_pairing_portFlags_of_interfaceFar`.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

set_option maxRecDepth 4096

variable (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)

private noncomputable def prepared :
    InterfaceCode host.boundaryCount (host.arity removed) :=
  host.prepareSubstitution hhost removed gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget) hinterface

/-- An old edge whose endpoint vertices both survive remains one
physical edge between their corresponding output ports. -/
theorem substituteReversedBoundary_hostEdge
    (first second : Fin host.vertexCount)
    (hfirst : first ≠ removed) (hsecond : second ≠ removed)
    (firstPort : Fin (host.arity first))
    (secondPort : Fin (host.arity second))
    (hpair : host.pairing (host.portFlag first firstPort) =
      host.portFlag second secondPort) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).pairing
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).portFlag
          (Fin.cast
            (host.substituteReversedBoundary_vertexCount hhost removed
              gadget hgadget hinterface).symm
            (Fin.castAdd gadget.vertexCount
              (host.survivingVertexEquiv removed ⟨first, hfirst⟩)))
          (Fin.cast
            (host.substituteReversedBoundary_arity_original hhost removed
              gadget hgadget hinterface first hfirst).symm firstPort)) =
      (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).portFlag
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.castAdd gadget.vertexCount
            (host.survivingVertexEquiv removed ⟨second, hsecond⟩)))
        (Fin.cast
          (host.substituteReversedBoundary_arity_original hhost removed
            gadget hgadget hinterface second hsecond).symm secondPort) := by
  let input := prepared host hhost removed gadget hgadget hinterface
  change (input.close (host.arity removed)).code.pairing _ = _
  apply input.close_pairing_of_survivingMate (host.arity removed)
  have hleft := substituteReversedBoundary_hostPort_origin
    host hhost removed gadget hgadget hinterface first hfirst firstPort
  change input.closeFlagEmbedding (host.arity removed) _ = _ at hleft
  have hright := substituteReversedBoundary_hostPort_origin
    host hhost removed gadget hgadget hinterface second hsecond secondPort
  change input.closeFlagEmbedding (host.arity removed) _ = _ at hright
  rw [hleft, hright]
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).pairing
      (Fin.castAdd gadget.flagCount (host.portFlag first firstPort)) =
    Fin.castAdd gadget.flagCount (host.portFlag second secondPort)
  simp [disjointUnion, reverseBoundary, relabelBoundary]
  exact hpair

/-- Every internal paired edge of the inserted gadget remains one
physical edge between its corresponding output ports. -/
theorem substituteReversedBoundary_gadgetEdge
    (first second : Fin gadget.vertexCount)
    (firstPort : Fin (gadget.arity first))
    (secondPort : Fin (gadget.arity second))
    (hpair : gadget.pairing (gadget.portFlag first firstPort) =
      gadget.portFlag second secondPort) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).pairing
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).portFlag
          (Fin.cast
            (host.substituteReversedBoundary_vertexCount hhost removed
              gadget hgadget hinterface).symm
            (Fin.natAdd (host.vertexCount - 1) first))
          (Fin.cast
            (host.substituteReversedBoundary_arity_gadget hhost removed
              gadget hgadget hinterface first).symm firstPort)) =
      (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).portFlag
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.natAdd (host.vertexCount - 1) second))
        (Fin.cast
          (host.substituteReversedBoundary_arity_gadget hhost removed
            gadget hgadget hinterface second).symm secondPort) := by
  let input := prepared host hhost removed gadget hgadget hinterface
  change (input.close (host.arity removed)).code.pairing _ = _
  apply input.close_pairing_of_survivingMate (host.arity removed)
  have hleft := substituteReversedBoundary_gadgetPort_origin
    host hhost removed gadget hgadget hinterface first firstPort
  change input.closeFlagEmbedding (host.arity removed) _ = _ at hleft
  have hright := substituteReversedBoundary_gadgetPort_origin
    host hhost removed gadget hgadget hinterface second secondPort
  change input.closeFlagEmbedding (host.arity removed) _ = _ at hright
  rw [hleft, hright]
  change ((host.exciseVertex hhost removed).disjointUnion
    gadget.reverseBoundary).pairing
      (Fin.natAdd host.flagCount (gadget.portFlag first firstPort)) =
    Fin.natAdd host.flagCount (gadget.portFlag second secondPort)
  simp [disjointUnion, reverseBoundary, relabelBoundary]
  exact hpair

/-- Gluing one selected host port to the reversed gadget boundary
creates the exact physical edge from the host far vertex to the
gadget far vertex. All four endpoints are actual vertex ports. -/
theorem substituteReversedBoundary_crossEdge
    (interfacePort : Fin (host.arity removed))
    (hostVertex : Fin host.vertexCount)
    (hhostVertex : hostVertex ≠ removed)
    (hostPort : Fin (host.arity hostVertex))
    (gadgetVertex : Fin gadget.vertexCount)
    (gadgetPort : Fin (gadget.arity gadgetVertex))
    (hhostFar : host.pairing
        (host.portFlag removed interfacePort) =
      host.portFlag hostVertex hostPort)
    (hgadgetFar : gadget.pairing
        (gadget.boundaryFlag
          (Fin.rev (Fin.cast hinterface.symm interfacePort))) =
      gadget.portFlag gadgetVertex gadgetPort) :
    (host.substituteReversedBoundary hhost removed
      gadget hgadget hinterface).pairing
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).portFlag
          (Fin.cast
            (host.substituteReversedBoundary_vertexCount hhost removed
              gadget hgadget hinterface).symm
            (Fin.castAdd gadget.vertexCount
              (host.survivingVertexEquiv removed
                ⟨hostVertex, hhostVertex⟩)))
          (Fin.cast
            (host.substituteReversedBoundary_arity_original hhost removed
              gadget hgadget hinterface hostVertex hhostVertex).symm
            hostPort)) =
      (host.substituteReversedBoundary hhost removed
        gadget hgadget hinterface).portFlag
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.natAdd (host.vertexCount - 1) gadgetVertex))
        (Fin.cast
          (host.substituteReversedBoundary_arity_gadget hhost removed
            gadget hgadget hinterface gadgetVertex).symm gadgetPort) := by
  let input := prepared host hhost removed gadget hgadget hinterface
  change (input.close (host.arity removed)).code.pairing _ = _
  apply input.close_pairing_interfaceFar (host.arity removed) interfacePort
  · have horigin := substituteReversedBoundary_hostPort_origin
      host hhost removed gadget hgadget hinterface
        hostVertex hhostVertex hostPort
    change input.closeFlagEmbedding (host.arity removed) _ = _ at horigin
    rw [horigin]
    change Fin.castAdd gadget.flagCount (host.portFlag hostVertex hostPort) =
      input.code.pairing (input.leftInterfaceFlag interfacePort)
    have hleftFlag := prepareReversed_leftInterfaceFlag
      host hhost removed gadget hgadget hinterface interfacePort
    change input.leftInterfaceFlag interfacePort = _ at hleftFlag
    rw [hleftFlag]
    change Fin.castAdd gadget.flagCount (host.portFlag hostVertex hostPort) =
      ((host.exciseVertex hhost removed).disjointUnion
        gadget.reverseBoundary).pairing
          (Fin.castAdd gadget.flagCount
            (host.portFlag removed interfacePort))
    simp [reverseBoundary, relabelBoundary]
    exact hhostFar.symm
  · have horigin := substituteReversedBoundary_gadgetPort_origin
      host hhost removed gadget hgadget hinterface
        gadgetVertex gadgetPort
    change input.closeFlagEmbedding (host.arity removed) _ = _ at horigin
    rw [horigin]
    change Fin.natAdd host.flagCount (gadget.portFlag gadgetVertex gadgetPort) =
      input.code.pairing (input.rightInterfaceFlag interfacePort)
    have hrightFlag := prepareReversed_rightInterfaceFlag
      host hhost removed gadget hgadget hinterface interfacePort
    change input.rightInterfaceFlag interfacePort = _ at hrightFlag
    rw [hrightFlag]
    change Fin.natAdd host.flagCount
        (gadget.portFlag gadgetVertex gadgetPort) =
      ((host.exciseVertex hhost removed).disjointUnion
        gadget.reverseBoundary).pairing
          (Fin.natAdd host.flagCount
            (gadget.boundaryFlag
              (Fin.rev (Fin.cast hinterface.symm interfacePort))))
    simp [reverseBoundary, relabelBoundary]
    exact hgadgetFar.symm

end Undec.Core.Holant.Diagram.ShapeCode
