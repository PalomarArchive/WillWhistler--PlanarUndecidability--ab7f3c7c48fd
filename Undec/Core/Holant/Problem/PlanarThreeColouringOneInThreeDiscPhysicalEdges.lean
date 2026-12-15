module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscPhysicalFibreCount
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionPhysicalEdges

/-!
# Physical edge classification in one inserted clause disc

The complete output pairing predicate implies the inequality at
every untouched host edge, every internal cell edge, and each actual
rewired host-cell edge. Conversely, these groups exhaust the output
pairing when every selected host port has a far endpoint at a
surviving vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

local notation "discShape" => insertOneInThreeClauseDisc

local notation:max "discColour" p:arg hp:arg c:arg hd:arg host:arg cell:arg =>
  Equiv.symm (oneInThreeDiscVertexBlockEquiv p hp c hd) (host, cell)

private noncomputable def survivorVertex
    (vertex : Fin (presentation.vertexCount - 1)) :
    Fin (discShape presentation hplane clause hdegree).vertexCount :=
  Fin.cast (oneInThreeDisc_vertexCount
    presentation hplane clause hdegree).symm
    (Fin.castAdd 11 vertex)

private noncomputable def cellVertex
    (vertex : Fin 11) :
    Fin (discShape presentation hplane clause hdegree).vertexCount :=
  Fin.cast (oneInThreeDisc_vertexCount
    presentation hplane clause hdegree).symm
    (Fin.natAdd (presentation.vertexCount - 1) vertex)

private theorem portFlag_transport
    (shape : ShapeCode) {first second : Fin shape.vertexCount}
    (hvertex : first = second)
    (port : Fin (shape.arity first)) :
    shape.portFlag first port =
      shape.portFlag second
        (Fin.cast (congrArg shape.arity hvertex) port) := by
  cases hvertex
  rfl

private theorem discColour_survivor
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (vertex : Fin (presentation.vertexCount - 1)) :
    discColour presentation hplane clause hdegree
      hostColour cellColour
      (survivorVertex presentation hplane clause hdegree vertex) =
    hostColour vertex := by
  have h := oneInThreeDiscVertexBlockEquiv_host
    presentation hplane clause hdegree
    ((oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree).symm
        (hostColour, cellColour)) vertex
  simpa [survivorVertex] using h.symm

private theorem discColour_cell
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (vertex : Fin 11) :
    discColour presentation hplane clause hdegree
      hostColour cellColour
      (cellVertex presentation hplane clause hdegree vertex) =
    cellColour vertex := by
  have h := oneInThreeDiscVertexBlockEquiv_cell
    presentation hplane clause hdegree
    ((oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree).symm
        (hostColour, cellColour)) vertex
  simpa [cellVertex] using h.symm

private theorem physical_port_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour))
    (first second : Fin (discShape
      presentation hplane clause hdegree).vertexCount)
    (firstPort : Fin ((discShape
      presentation hplane clause hdegree).arity first))
    (secondPort : Fin ((discShape
      presentation hplane clause hdegree).arity second))
    (hpair : (discShape
      presentation hplane clause hdegree).pairing
        ((discShape presentation hplane clause hdegree).portFlag
          first firstPort) =
        (discShape presentation hplane clause hdegree).portFlag
          second secondPort) :
    discColour presentation hplane clause hdegree
      hostColour cellColour second ≠
    discColour presentation hplane clause hdegree
      hostColour cellColour first :=
  ClosedShapeVertexEdgesProper.port_ne _
    (insertOneInThreeClauseDisc_wellFormed
      presentation hplane clause hdegree)
    _ _ hphysical first second firstPort secondPort hpair

private theorem discInterface
    (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

/-- Every removed-clause port has an actual far endpoint at a
different host vertex. This rules out a self-loop at the selected
clause site without banning loops or parallel edges elsewhere. -/
def OneInThreeClauseHostPortEnded : Prop :=
  ∀ interfacePort : Fin (presentation.arity clause),
    ∃ hostVertex : Fin presentation.vertexCount,
      ∃ _hne : hostVertex ≠ clause,
        ∃ hostPort : Fin (presentation.arity hostVertex),
          presentation.toShapeCode.pairing
              (presentation.toShapeCode.portFlag
                clause interfacePort) =
            presentation.toShapeCode.portFlag
              hostVertex hostPort

/-- Properness of precisely the host edges whose endpoints both
survive the selected vertex replacement. -/
def OneInThreeDiscHostEdgesProper
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3) : Prop :=
  ∀ (first second : Fin presentation.vertexCount)
    (hfirst : first ≠ clause) (hsecond : second ≠ clause)
    (firstPort : Fin (presentation.arity first))
    (secondPort : Fin (presentation.arity second)),
      presentation.toShapeCode.pairing
          (presentation.toShapeCode.portFlag first firstPort) =
        presentation.toShapeCode.portFlag second secondPort →
      hostColour
          (presentation.toShapeCode.survivingVertexEquiv
            clause ⟨second, hsecond⟩) ≠
        hostColour
          (presentation.toShapeCode.survivingVertexEquiv
            clause ⟨first, hfirst⟩)

/-- Properness of the actual rewired edge at each of the three
reversed boundary positions, for every certified host far-end
witness. -/
def OneInThreeDiscCrossEdgesProper
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3) : Prop :=
  ∀ (interfacePort : Fin (presentation.arity clause))
    (hostVertex : Fin presentation.vertexCount)
    (hne : hostVertex ≠ clause)
    (hostPort : Fin (presentation.arity hostVertex)),
      presentation.toShapeCode.pairing
          (presentation.toShapeCode.portFlag clause interfacePort) =
        presentation.toShapeCode.portFlag hostVertex hostPort →
      cellColour
          ((![3, 4, 5] : Fin 3 → Fin 11)
            (Fin.rev (Fin.cast hdegree interfacePort))) ≠
        hostColour
          (presentation.toShapeCode.survivingVertexEquiv
            clause ⟨hostVertex, hne⟩)

/-- The three source-level edge groups to be used by a framed
one-in-three fibre theorem. -/
def OneInThreeDiscEdgeConstraints
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3) : Prop :=
  OneInThreeDiscHostEdgesProper
      presentation clause hostColour ∧
    oneInThreeClauseEdgesProper cellColour ∧
    OneInThreeDiscCrossEdgesProper
      presentation clause hdegree hostColour cellColour

/-- Every untouched physical host edge enforces exactly the
inequality between its surviving host vertex colours. -/
theorem oneInThreeDiscPhysical_hostEdge_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour))
    (first second : Fin presentation.vertexCount)
    (hfirst : first ≠ clause) (hsecond : second ≠ clause)
    (firstPort : Fin (presentation.arity first))
    (secondPort : Fin (presentation.arity second))
    (hpair : presentation.toShapeCode.pairing
        (presentation.toShapeCode.portFlag first firstPort) =
      presentation.toShapeCode.portFlag second secondPort) :
    hostColour
        (presentation.toShapeCode.survivingVertexEquiv
          clause ⟨second, hsecond⟩) ≠
      hostColour
        (presentation.toShapeCode.survivingVertexEquiv
          clause ⟨first, hfirst⟩) := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  have hphysicalEdge := host.substituteReversedBoundary_hostEdge
    hhost clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)
    first second hfirst hsecond firstPort secondPort hpair
  have hne := physical_port_ne
    presentation hplane clause hdegree
    hostColour cellColour hphysical
    (survivorVertex presentation hplane clause hdegree
      (host.survivingVertexEquiv clause ⟨first, hfirst⟩))
    (survivorVertex presentation hplane clause hdegree
      (host.survivingVertexEquiv clause ⟨second, hsecond⟩))
    (Fin.cast (host.substituteReversedBoundary_arity_original
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      first hfirst).symm firstPort)
    (Fin.cast (host.substituteReversedBoundary_arity_original
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      second hsecond).symm secondPort)
    (by exact hphysicalEdge)
  have hfirstColour := discColour_survivor
    presentation hplane clause hdegree hostColour cellColour
    (host.survivingVertexEquiv clause ⟨first, hfirst⟩)
  have hsecondColour := discColour_survivor
    presentation hplane clause hdegree hostColour cellColour
    (host.survivingVertexEquiv clause ⟨second, hsecond⟩)
  rw [hfirstColour, hsecondColour] at hne
  exact hne

/-- Every actual internal cell edge enforces exactly the inequality
between its two inserted cell vertex colours. -/
theorem oneInThreeDiscPhysical_cellEdge_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour))
    (first second : Fin 11)
    (firstPort : Fin (oneInThreeClauseOpenShape.arity first))
    (secondPort : Fin (oneInThreeClauseOpenShape.arity second))
    (hpair : oneInThreeClauseOpenShape.pairing
        (oneInThreeClauseOpenShape.portFlag first firstPort) =
      oneInThreeClauseOpenShape.portFlag second secondPort) :
    cellColour second ≠ cellColour first := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  have hphysicalEdge := host.substituteReversedBoundary_gadgetEdge
    hhost clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)
    first second firstPort secondPort hpair
  have hne := physical_port_ne
    presentation hplane clause hdegree
    hostColour cellColour hphysical
    (cellVertex presentation hplane clause hdegree first)
    (cellVertex presentation hplane clause hdegree second)
    (Fin.cast (host.substituteReversedBoundary_arity_gadget
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      first).symm firstPort)
    (Fin.cast (host.substituteReversedBoundary_arity_gadget
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      second).symm secondPort)
    (by exact hphysicalEdge)
  have hfirstColour := discColour_cell
    presentation hplane clause hdegree hostColour cellColour first
  have hsecondColour := discColour_cell
    presentation hplane clause hdegree hostColour cellColour second
  rw [hfirstColour, hsecondColour] at hne
  exact hne

/-- The genuinely rewired edge at each reversed interface port
forces different host far-end and cell far-end colours. -/
theorem oneInThreeDiscPhysical_crossEdge_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour))
    (interfacePort : Fin (presentation.arity clause))
    (hostVertex : Fin presentation.vertexCount)
    (hhostVertex : hostVertex ≠ clause)
    (hostPort : Fin (presentation.arity hostVertex))
    (gadgetVertex : Fin 11)
    (gadgetPort : Fin (oneInThreeClauseOpenShape.arity gadgetVertex))
    (hhostFar : presentation.toShapeCode.pairing
        (presentation.toShapeCode.portFlag clause interfacePort) =
      presentation.toShapeCode.portFlag hostVertex hostPort)
    (hgadgetFar : oneInThreeClauseOpenShape.pairing
        (oneInThreeClauseOpenShape.boundaryFlag
          (Fin.rev (Fin.cast
            (by exact (discInterface presentation clause hdegree).symm)
            interfacePort))) =
      oneInThreeClauseOpenShape.portFlag gadgetVertex gadgetPort) :
    cellColour gadgetVertex ≠
      hostColour
        (presentation.toShapeCode.survivingVertexEquiv
          clause ⟨hostVertex, hhostVertex⟩) := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  have hphysicalEdge := host.substituteReversedBoundary_crossEdge
    hhost clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)
    interfacePort hostVertex hhostVertex hostPort
    gadgetVertex gadgetPort hhostFar hgadgetFar
  have hne := physical_port_ne
    presentation hplane clause hdegree
    hostColour cellColour hphysical
    (survivorVertex presentation hplane clause hdegree
      (host.survivingVertexEquiv clause ⟨hostVertex, hhostVertex⟩))
    (cellVertex presentation hplane clause hdegree gadgetVertex)
    (Fin.cast (host.substituteReversedBoundary_arity_original
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      hostVertex hhostVertex).symm hostPort)
    (Fin.cast (host.substituteReversedBoundary_arity_gadget
      hhost clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (discInterface presentation clause hdegree)
      gadgetVertex).symm gadgetPort)
    (by exact hphysicalEdge)
  have hhostColour := discColour_survivor
    presentation hplane clause hdegree hostColour cellColour
      (host.survivingVertexEquiv clause ⟨hostVertex, hhostVertex⟩)
  have hcellColour := discColour_cell
    presentation hplane clause hdegree hostColour cellColour gadgetVertex
  rw [hhostColour, hcellColour] at hne
  exact hne

/-- Each of the seventeen physical core edges appears as an actual
paired pair of internal open-cell vertex ports. -/
private theorem clauseCoreEdge_ports
    (edge : Fin 17) :
    ∃ (firstPort : Fin
          (oneInThreeClauseOpenShape.arity
            (oneInThreeClauseEdge edge).1))
      (secondPort : Fin
          (oneInThreeClauseOpenShape.arity
            (oneInThreeClauseEdge edge).2)),
      oneInThreeClauseOpenShape.pairing
          (oneInThreeClauseOpenShape.portFlag
            (oneInThreeClauseEdge edge).1 firstPort) =
        oneInThreeClauseOpenShape.portFlag
          (oneInThreeClauseEdge edge).2 secondPort := by
  fin_cases edge <;> decide

/-- The full output physical pairing enforces all seventeen proper
edges of the original one-in-three clause core. -/
theorem oneInThreeDiscPhysical_cellCoreProper
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour)) :
    oneInThreeClauseEdgesProper cellColour := by
  intro edge
  obtain ⟨firstPort, secondPort, hpair⟩ :=
    clauseCoreEdge_ports edge
  exact (oneInThreeDiscPhysical_cellEdge_ne
    presentation hplane clause hdegree
    hostColour cellColour hphysical
    (oneInThreeClauseEdge edge).1
    (oneInThreeClauseEdge edge).2
    firstPort secondPort hpair).symm

private theorem finRotateThree_ne (colour : Fin 3) :
    colour ≠ finRotate 3 colour := by
  fin_cases colour <;> decide

/-- The seventeen core-edge inequalities suffice for every internal
pair of open-cell vertex ports. The three pendant boundary colours
can be chosen independently and are not a common vertex. -/
theorem oneInThreeClauseOpenInternal_port_ne_of_core
    (cellColour : Fin 11 → Fin 3)
    (hcore : oneInThreeClauseEdgesProper cellColour)
    (first second : Fin 11)
    (firstPort : Fin (oneInThreeClauseOpenShape.arity first))
    (secondPort : Fin (oneInThreeClauseOpenShape.arity second))
    (hpair : oneInThreeClauseOpenShape.pairing
        (oneInThreeClauseOpenShape.portFlag first firstPort) =
      oneInThreeClauseOpenShape.portFlag second secondPort) :
    cellColour second ≠ cellColour first := by
  let boundaryColour : Fin 3 → Fin 3 :=
    fun port => finRotate 3
      (cellColour ((![3, 4, 5] : Fin 3 → Fin 11) port))
  have hboundary (port : Fin 3) :
      cellColour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
        boundaryColour port :=
    finRotateThree_ne _
  have hproper : OpenShapeProperThreeColouring
      oneInThreeClauseOpenShape
      (oneInThreeClauseOpenFlagColour
        cellColour boundaryColour) := by
    apply (oneInThreeClauseOpenFlagColour_iff
      cellColour boundaryColour).mpr
    exact ⟨hcore, hboundary 0, hboundary 1, hboundary 2⟩
  have hedge := hproper.2
    (oneInThreeClauseOpenShape.portFlag first firstPort)
  rw [hpair] at hedge
  change (oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag second secondPort)).elim
        cellColour boundaryColour ≠
    (oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag first firstPort)).elim
        cellColour boundaryColour at hedge
  have hattachSecond : oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag second secondPort) =
        Sum.inl second :=
    oneInThreeClauseOpenShape_wellFormed.attach_portFlag
      second secondPort
  have hattachFirst : oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag first firstPort) =
        Sum.inl first :=
    oneInThreeClauseOpenShape_wellFormed.attach_portFlag
      first firstPort
  rw [hattachSecond, hattachFirst] at hedge
  exact hedge

/-- The three pendant boundary legs end at the actual signal
vertices 3, 4, and 5. -/
private theorem clauseOpenPendantPort
    (boundary : Fin 3) :
    ∃ port : Fin
        (oneInThreeClauseOpenShape.arity
          ((![3, 4, 5] : Fin 3 → Fin 11) boundary)),
      oneInThreeClauseOpenShape.pairing
          (oneInThreeClauseOpenShape.boundaryFlag boundary) =
        oneInThreeClauseOpenShape.portFlag
          ((![3, 4, 5] : Fin 3 → Fin 11) boundary) port := by
  fin_cases boundary <;> decide

/-- Every physical interface edge connects its surviving host far
vertex to the signal vertex at the reversed gadget boundary port. -/
theorem oneInThreeDiscPhysical_signalCross_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour))
    (interfacePort : Fin (presentation.arity clause))
    (hostVertex : Fin presentation.vertexCount)
    (hhostVertex : hostVertex ≠ clause)
    (hostPort : Fin (presentation.arity hostVertex))
    (hhostFar : presentation.toShapeCode.pairing
        (presentation.toShapeCode.portFlag clause interfacePort) =
      presentation.toShapeCode.portFlag hostVertex hostPort) :
    cellColour
        ((![3, 4, 5] : Fin 3 → Fin 11)
          (Fin.rev (Fin.cast
            (by exact (discInterface presentation clause hdegree).symm)
            interfacePort))) ≠
      hostColour
        (presentation.toShapeCode.survivingVertexEquiv
          clause ⟨hostVertex, hhostVertex⟩) := by
  let boundary : Fin 3 :=
    Fin.rev (Fin.cast
      (discInterface presentation clause hdegree).symm interfacePort)
  obtain ⟨gadgetPort, hgadgetFar⟩ :=
    clauseOpenPendantPort boundary
  exact oneInThreeDiscPhysical_crossEdge_ne
    presentation hplane clause hdegree
    hostColour cellColour hphysical
    interfacePort hostVertex hhostVertex hostPort
    ((![3, 4, 5] : Fin 3 → Fin 11) boundary)
    gadgetPort hhostFar hgadgetFar

/-! The converse edge check first classifies one output port by its
source endpoint. The two helper statements retain the exact output
port and do not assume a common boundary vertex for the three legs. -/

private theorem discHostFirstPort_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hhostEdges : OneInThreeDiscHostEdgesProper
      presentation clause hostColour)
    (hcross : OneInThreeDiscCrossEdgesProper
      presentation clause hdegree hostColour cellColour)
    (first : Fin presentation.vertexCount)
    (hfirst : first ≠ clause)
    (firstPort : Fin (presentation.arity first)) :
    closedShapeAttachedColour
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour)
      ((discShape presentation hplane clause hdegree).pairing
        ((discShape presentation hplane clause hdegree).portFlag
          (survivorVertex presentation hplane clause hdegree
            (presentation.toShapeCode.survivingVertexEquiv
              clause ⟨first, hfirst⟩))
          (Fin.cast
            (presentation.toShapeCode.substituteReversedBoundary_arity_original
              (presentation.toShapeCode_wellFormed hplane.1)
              clause oneInThreeClauseOpenShape
              oneInThreeClauseOpenShape_wellFormed
              (discInterface presentation clause hdegree)
              first hfirst).symm firstPort))) ≠
    hostColour (presentation.toShapeCode.survivingVertexEquiv
      clause ⟨first, hfirst⟩) := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  let out := discShape presentation hplane clause hdegree
  let hout := insertOneInThreeClauseDisc_wellFormed
    presentation hplane clause hdegree
  let hclosed := (insertOneInThreeClauseDisc_sizes
    presentation hplane clause hdegree).2.2
  let col := discColour presentation hplane clause hdegree
    hostColour cellColour
  let mate := host.pairing (host.portFlag first firstPort)
  cases hattach : host.attach mate with
  | inl second =>
      obtain ⟨secondPort, hsecondPort⟩ :=
        hhost.portFlag_complete second mate hattach
      have hpair : host.pairing (host.portFlag first firstPort) =
          host.portFlag second secondPort := hsecondPort.symm
      by_cases hsecond : second = clause
      · subst second
        have hfar : host.pairing (host.portFlag clause secondPort) =
            host.portFlag first firstPort := by
          rw [← hpair]
          exact hhost.pairing_involutive _
        let boundary : Fin 3 :=
          Fin.rev (Fin.cast
            (discInterface presentation clause hdegree).symm
              secondPort)
        obtain ⟨gadgetPort, hgadgetFar⟩ :=
          clauseOpenPendantPort boundary
        have houtput := presentation.toShapeCode.substituteReversedBoundary_crossEdge
          hhost clause oneInThreeClauseOpenShape
          oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree)
          secondPort first hfirst firstPort
          ((![3, 4, 5] : Fin 3 → Fin 11) boundary)
          gadgetPort hfar hgadgetFar
        have hne := hcross secondPort first hfirst firstPort hfar
        let firstFlag : Fin out.flagCount :=
          out.portFlag
            (survivorVertex presentation hplane clause hdegree
              (host.survivingVertexEquiv clause ⟨first, hfirst⟩))
            (Fin.cast
              (host.substituteReversedBoundary_arity_original
                hhost clause oneInThreeClauseOpenShape
                oneInThreeClauseOpenShape_wellFormed
                (discInterface presentation clause hdegree)
                first hfirst).symm firstPort)
        have houtput' : out.pairing firstFlag =
            out.portFlag
              (cellVertex presentation hplane clause hdegree
                ((![3, 4, 5] : Fin 3 → Fin 11) boundary))
              (Fin.cast
                (host.substituteReversedBoundary_arity_gadget
                  hhost clause oneInThreeClauseOpenShape
                  oneInThreeClauseOpenShape_wellFormed
                  (discInterface presentation clause hdegree)
                  ((![3, 4, 5] : Fin 3 → Fin 11) boundary)).symm
                  gadgetPort) := by
          exact houtput
        change closedShapeAttachedColour out hclosed col
          (out.pairing firstFlag) ≠ _
        rw [houtput',
          closedShapeAttachedColour_port out hout hclosed col]
        have hcellCol : col
            (cellVertex presentation hplane clause hdegree
              ((![3, 4, 5] : Fin 3 → Fin 11) boundary)) =
            cellColour ((![3, 4, 5] : Fin 3 → Fin 11) boundary) := by
          exact discColour_cell presentation hplane clause hdegree
            hostColour cellColour _
        rw [hcellCol]
        exact hne
      · have houtput := presentation.toShapeCode.substituteReversedBoundary_hostEdge
          hhost clause oneInThreeClauseOpenShape
          oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree)
          first second hfirst hsecond firstPort secondPort hpair
        have hne := hhostEdges first second hfirst hsecond
          firstPort secondPort hpair
        let firstFlag : Fin out.flagCount :=
          out.portFlag
            (survivorVertex presentation hplane clause hdegree
              (host.survivingVertexEquiv clause ⟨first, hfirst⟩))
            (Fin.cast
              (host.substituteReversedBoundary_arity_original
                hhost clause oneInThreeClauseOpenShape
                oneInThreeClauseOpenShape_wellFormed
                (discInterface presentation clause hdegree)
                first hfirst).symm firstPort)
        have houtput' : out.pairing firstFlag =
            out.portFlag
              (survivorVertex presentation hplane clause hdegree
                (host.survivingVertexEquiv clause ⟨second, hsecond⟩))
              (Fin.cast
                (host.substituteReversedBoundary_arity_original
                  hhost clause oneInThreeClauseOpenShape
                  oneInThreeClauseOpenShape_wellFormed
                  (discInterface presentation clause hdegree)
                  second hsecond).symm secondPort) := by
          exact houtput
        change closedShapeAttachedColour out hclosed col
          (out.pairing firstFlag) ≠ _
        rw [houtput',
          closedShapeAttachedColour_port out hout hclosed col]
        have hhostCol : col
            (survivorVertex presentation hplane clause hdegree
              (host.survivingVertexEquiv clause ⟨second, hsecond⟩)) =
            hostColour (host.survivingVertexEquiv clause
              ⟨second, hsecond⟩) := by
          exact discColour_survivor presentation hplane clause hdegree
            hostColour cellColour _
        rw [hhostCol]
        exact hne
  | inr boundary =>
      exact (Fin.elim0 boundary)

private theorem clauseOpenBoundary_port_vertex
    (boundary : Fin 3)
    (vertex : Fin 11)
    (port : Fin (oneInThreeClauseOpenShape.arity vertex))
    (hpair : oneInThreeClauseOpenShape.pairing
        (oneInThreeClauseOpenShape.portFlag vertex port) =
      oneInThreeClauseOpenShape.boundaryFlag boundary) :
    vertex = (![3, 4, 5] : Fin 3 → Fin 11) boundary := by
  have hreverse : oneInThreeClauseOpenShape.pairing
      (oneInThreeClauseOpenShape.boundaryFlag boundary) =
      oneInThreeClauseOpenShape.portFlag vertex port := by
    rw [← hpair]
    exact oneInThreeClauseOpenShape_wellFormed.pairing_involutive _
  obtain ⟨signalPort, hsignal⟩ := clauseOpenPendantPort boundary
  have heq : oneInThreeClauseOpenShape.portFlag vertex port =
      oneInThreeClauseOpenShape.portFlag
        ((![3, 4, 5] : Fin 3 → Fin 11) boundary) signalPort := by
    rw [← hreverse]
    exact hsignal
  have hatt := congrArg oneInThreeClauseOpenShape.attach heq
  have hfirstAttach : oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag vertex port) = Sum.inl vertex :=
    oneInThreeClauseOpenShape_wellFormed.attach_portFlag vertex port
  have hsignalAttach : oneInThreeClauseOpenShape.attach
      (oneInThreeClauseOpenShape.portFlag
        ((![3, 4, 5] : Fin 3 → Fin 11) boundary) signalPort) =
      Sum.inl ((![3, 4, 5] : Fin 3 → Fin 11) boundary) :=
    oneInThreeClauseOpenShape_wellFormed.attach_portFlag _ signalPort
  rw [hfirstAttach, hsignalAttach] at hatt
  exact Sum.inl.inj hatt

private theorem discCellFirstPort_ne
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause)
    (hcore : oneInThreeClauseEdgesProper cellColour)
    (hcross : OneInThreeDiscCrossEdgesProper
      presentation clause hdegree hostColour cellColour)
    (first : Fin 11)
    (firstPort : Fin (oneInThreeClauseOpenShape.arity first)) :
    closedShapeAttachedColour
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour)
      ((discShape presentation hplane clause hdegree).pairing
        ((discShape presentation hplane clause hdegree).portFlag
          (cellVertex presentation hplane clause hdegree first)
          (Fin.cast
            (presentation.toShapeCode.substituteReversedBoundary_arity_gadget
              (presentation.toShapeCode_wellFormed hplane.1)
              clause oneInThreeClauseOpenShape
              oneInThreeClauseOpenShape_wellFormed
              (discInterface presentation clause hdegree)
              first).symm firstPort))) ≠
    cellColour first := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  let gadget := oneInThreeClauseOpenShape
  let hgadget := oneInThreeClauseOpenShape_wellFormed
  let out := discShape presentation hplane clause hdegree
  let hout := insertOneInThreeClauseDisc_wellFormed
    presentation hplane clause hdegree
  let hclosed := (insertOneInThreeClauseDisc_sizes
    presentation hplane clause hdegree).2.2
  let col := discColour presentation hplane clause hdegree
    hostColour cellColour
  let mate := gadget.pairing (gadget.portFlag first firstPort)
  cases hattach : gadget.attach mate with
  | inl second =>
      obtain ⟨secondPort, hsecondPort⟩ :=
        hgadget.portFlag_complete second mate hattach
      have hpair : gadget.pairing (gadget.portFlag first firstPort) =
          gadget.portFlag second secondPort := hsecondPort.symm
      have hne := oneInThreeClauseOpenInternal_port_ne_of_core
        cellColour hcore first second firstPort secondPort hpair
      have houtput := host.substituteReversedBoundary_gadgetEdge
        hhost clause gadget hgadget
        (discInterface presentation clause hdegree)
        first second firstPort secondPort hpair
      let firstFlag : Fin out.flagCount :=
        out.portFlag
          (cellVertex presentation hplane clause hdegree first)
          (Fin.cast
            (host.substituteReversedBoundary_arity_gadget
              hhost clause gadget hgadget
              (discInterface presentation clause hdegree)
              first).symm firstPort)
      have houtput' : out.pairing firstFlag =
          out.portFlag
            (cellVertex presentation hplane clause hdegree second)
            (Fin.cast
              (host.substituteReversedBoundary_arity_gadget
                hhost clause gadget hgadget
                (discInterface presentation clause hdegree)
                second).symm secondPort) := by
        exact houtput
      change closedShapeAttachedColour out hclosed col
        (out.pairing firstFlag) ≠ _
      rw [houtput', closedShapeAttachedColour_port out hout hclosed col]
      have hcellCol : col
          (cellVertex presentation hplane clause hdegree second) =
          cellColour second := by
        exact discColour_cell presentation hplane clause hdegree
          hostColour cellColour second
      rw [hcellCol]
      exact hne
  | inr boundary =>
      have hpair : gadget.pairing (gadget.portFlag first firstPort) =
          gadget.boundaryFlag boundary := by
        exact hgadget.boundaryFlag_complete boundary mate hattach
      have hvertex := clauseOpenBoundary_port_vertex
        boundary first firstPort hpair
      let interfacePort : Fin (presentation.arity clause) :=
        Fin.cast (discInterface presentation clause hdegree)
          (Fin.rev boundary)
      have hboundary : Fin.rev (Fin.cast
          (discInterface presentation clause hdegree).symm
            interfacePort) = boundary := by
        have hcast : Fin.cast
            (discInterface presentation clause hdegree).symm
              interfacePort = boundary.rev := by
          apply Fin.ext
          rfl
        rw [hcast]
        exact Fin.rev_rev boundary
      obtain ⟨hostVertex, hne, hostPort, hfar⟩ :=
        hhostEnded interfacePort
      have hgadgetFar : gadget.pairing
          (gadget.boundaryFlag
            (Fin.rev (Fin.cast
              (discInterface presentation clause hdegree).symm
              interfacePort))) =
          gadget.portFlag first firstPort := by
        rw [hboundary, ← hpair]
        exact hgadget.pairing_involutive _
      have houtput := host.substituteReversedBoundary_crossEdge
        hhost clause gadget hgadget
        (discInterface presentation clause hdegree)
        interfacePort hostVertex hne hostPort
        first firstPort hfar hgadgetFar
      let hostFlag : Fin out.flagCount :=
        out.portFlag
          (survivorVertex presentation hplane clause hdegree
            (host.survivingVertexEquiv clause ⟨hostVertex, hne⟩))
          (Fin.cast
            (host.substituteReversedBoundary_arity_original
              hhost clause gadget hgadget
              (discInterface presentation clause hdegree)
              hostVertex hne).symm hostPort)
      let firstFlag : Fin out.flagCount :=
        out.portFlag
          (cellVertex presentation hplane clause hdegree first)
          (Fin.cast
            (host.substituteReversedBoundary_arity_gadget
              hhost clause gadget hgadget
              (discInterface presentation clause hdegree)
              first).symm firstPort)
      have houtput' : out.pairing hostFlag = firstFlag := by
        exact houtput
      have houtput'' : out.pairing firstFlag = hostFlag := by
        rw [← houtput']
        exact hout.pairing_involutive _
      change closedShapeAttachedColour out hclosed col
        (out.pairing firstFlag) ≠ _
      rw [houtput'', closedShapeAttachedColour_port out hout hclosed col]
      have hhostCol : col
          (survivorVertex presentation hplane clause hdegree
            (host.survivingVertexEquiv clause ⟨hostVertex, hne⟩)) =
          hostColour (host.survivingVertexEquiv clause
            ⟨hostVertex, hne⟩) := by
        exact discColour_survivor presentation hplane clause hdegree
          hostColour cellColour _
      rw [hhostCol]
      have hcrossNe := hcross interfacePort hostVertex hne hostPort hfar
      have hboundary' :
          (Fin.cast hdegree interfacePort).rev = boundary := by
        exact hboundary
      rw [hboundary', ← hvertex] at hcrossNe
      exact hcrossNe.symm

/-- For a degree-three host vertex whose three incidences genuinely
leave the selected vertex, the three concrete edge groups exhaust
every paired port of the official substituted shape. -/
theorem oneInThreeDiscPhysical_of_constraints
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause)
    (hconstraints : OneInThreeDiscEdgeConstraints
      presentation clause hdegree hostColour cellColour) :
    ClosedShapeVertexEdgesProper
      (discShape presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      (discColour presentation hplane clause hdegree
        hostColour cellColour) := by
  let out := discShape presentation hplane clause hdegree
  let hout := insertOneInThreeClauseDisc_wellFormed
    presentation hplane clause hdegree
  let hclosed := (insertOneInThreeClauseDisc_sizes
    presentation hplane clause hdegree).2.2
  let col := discColour presentation hplane clause hdegree
    hostColour cellColour
  intro flag
  obtain ⟨vertex, port, hflag⟩ :=
    out.closed_flag_is_port hout hclosed flag
  rw [← hflag]
  rw [closedShapeAttachedColour_port out hout hclosed col]
  let raw : Fin ((presentation.vertexCount - 1) + 11) :=
    Fin.cast (oneInThreeDisc_vertexCount
      presentation hplane clause hdegree) vertex
  have hvertex : vertex = Fin.cast
      (oneInThreeDisc_vertexCount
        presentation hplane clause hdegree).symm raw := by
    simp [raw]
  let rawPort : Fin (out.arity (Fin.cast
      (oneInThreeDisc_vertexCount
        presentation hplane clause hdegree).symm raw)) :=
    Fin.cast (congrArg out.arity hvertex) port
  have hportFlag : out.portFlag vertex port =
      out.portFlag (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm raw) rawPort := by
    cases hvertex
    rfl
  have hall : ∀ (raw : Fin ((presentation.vertexCount - 1) + 11))
      (rawPort : Fin (out.arity (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm raw))),
      closedShapeAttachedColour out hclosed col
        (out.pairing (out.portFlag
          (Fin.cast (oneInThreeDisc_vertexCount
            presentation hplane clause hdegree).symm raw)
          rawPort)) ≠
        col (Fin.cast (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm raw) := by
    intro raw rawPort
    induction raw using Fin.addCases with
    | left survivor =>
        let first :=
          (presentation.toShapeCode.survivingVertexEquiv clause).symm survivor
        have hsurvivor : presentation.toShapeCode.survivingVertexEquiv
            clause first = survivor := Equiv.apply_symm_apply _ _
        have harity :=
          presentation.toShapeCode.substituteReversedBoundary_arity_survivor
            (presentation.toShapeCode_wellFormed hplane.1)
            clause oneInThreeClauseOpenShape
            oneInThreeClauseOpenShape_wellFormed
            (discInterface presentation clause hdegree) survivor
        let firstPort : Fin (presentation.arity first.val) :=
          Fin.cast harity rawPort
        have h := discHostFirstPort_ne presentation hplane clause hdegree
          hostColour cellColour hconstraints.1 hconstraints.2.2
          first.val first.property firstPort
        have hfirstIndex :
            presentation.toShapeCode.survivingVertexEquiv clause
              ⟨first.val, first.property⟩ = survivor := hsurvivor
        convert h using 1
        · have hv : Fin.cast (oneInThreeDisc_vertexCount
              presentation hplane clause hdegree).symm
                (Fin.castAdd 11 survivor) =
              survivorVertex presentation hplane clause hdegree
                (presentation.toShapeCode.survivingVertexEquiv
                  clause ⟨first.val, first.property⟩) := by
            apply Fin.ext
            simp [survivorVertex, hfirstIndex]
          have hp : Fin.cast (congrArg out.arity hv) rawPort =
              Fin.cast
                (presentation.toShapeCode.substituteReversedBoundary_arity_original
                  (presentation.toShapeCode_wellFormed hplane.1)
                  clause oneInThreeClauseOpenShape
                  oneInThreeClauseOpenShape_wellFormed
                  (discInterface presentation clause hdegree)
                  first.val first.property).symm firstPort := by
            apply Fin.ext
            rfl
          have hflagEq : out.portFlag
              (Fin.cast (oneInThreeDisc_vertexCount
                presentation hplane clause hdegree).symm
                  (Fin.castAdd 11 survivor)) rawPort =
              out.portFlag
                (survivorVertex presentation hplane clause hdegree
                  (presentation.toShapeCode.survivingVertexEquiv
                    clause ⟨first.val, first.property⟩))
                (Fin.cast
                  (presentation.toShapeCode.substituteReversedBoundary_arity_original
                    (presentation.toShapeCode_wellFormed hplane.1)
                    clause oneInThreeClauseOpenShape
                    oneInThreeClauseOpenShape_wellFormed
                    (discInterface presentation clause hdegree)
                    first.val first.property).symm firstPort) := by
            calc
              _ = out.portFlag _ (Fin.cast (congrArg out.arity hv)
                  rawPort) := portFlag_transport out hv rawPort
              _ = _ := congrArg (out.portFlag _) hp
          exact congrArg
            (fun f => closedShapeAttachedColour out hclosed col
              (out.pairing f)) hflagEq
        · change discColour presentation hplane clause hdegree
            hostColour cellColour
              (survivorVertex presentation hplane clause hdegree
                survivor) =
              hostColour (presentation.toShapeCode.survivingVertexEquiv
                clause ⟨first.val, first.property⟩)
          rw [hfirstIndex]
          exact discColour_survivor presentation hplane clause hdegree
            hostColour cellColour survivor
    | right cell =>
        have harity :=
          presentation.toShapeCode.substituteReversedBoundary_arity_gadget
            (presentation.toShapeCode_wellFormed hplane.1)
            clause oneInThreeClauseOpenShape
            oneInThreeClauseOpenShape_wellFormed
            (discInterface presentation clause hdegree) cell
        let firstPort : Fin (oneInThreeClauseOpenShape.arity cell) :=
          Fin.cast harity rawPort
        have h := discCellFirstPort_ne presentation hplane clause hdegree
          hostColour cellColour hhostEnded hconstraints.2.1
          hconstraints.2.2 cell firstPort
        convert h using 1
        · rfl
        · exact discColour_cell presentation hplane clause hdegree
            hostColour cellColour cell
  rw [hportFlag, hvertex]
  exact hall raw rawPort

end Undec.Core.Holant.Problem
