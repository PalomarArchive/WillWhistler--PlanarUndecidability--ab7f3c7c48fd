module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenPhysicalConnected
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClauseDiscOfficial
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionPhysicalEdges
public import Undec.Core.Holant.Source.MapOrderedPhysicalVertexStep
public import Undec.Core.Holant.Source.MapOrderedVertexDeletionBoundary
public import Undec.Core.Holant.Source.FiniteRelationVertexReplacement

/-!
# Connectedness of an ordered one-in-three clause-disc replacement

The host and cell physical-edge graphs are connected. The oriented
substitution transports their internal edges and supplies actual
cross edges at the three interface ports. This file combines those
checked resources into a connectedness theorem for every ordered
degree-three host vertex, under an explicit positive-arity condition
on the host presentation. No source-paid presentation algorithm is
claimed here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.ShapeCode

set_option maxRecDepth 4096

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)

private theorem discInterface (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

private noncomputable def discShape (hdegree : presentation.arity clause = 3) : ShapeCode :=
  presentation.toShapeCode.substituteReversedBoundary
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)

private theorem discShape_eq_insert (hdegree : presentation.arity clause = 3) :
    discShape presentation hplane clause hdegree =
      insertOneInThreeClauseDisc presentation hplane clause hdegree := by
  rfl

private theorem discShape_vertexCount (hdegree : presentation.arity clause = 3) :
    (discShape presentation hplane clause hdegree).vertexCount =
      (presentation.vertexCount - 1) + 11 := by
  exact presentation.toShapeCode.substituteReversedBoundary_vertexCount
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)

/-- The actual output vertex corresponding to an inserted cell
vertex, in the second vertex block. -/
private noncomputable def discCellMap
    (hdegree : presentation.arity clause = 3)
    (vertex : Fin oneInThreeClauseOpenShape.vertexCount) :
    Fin (discShape presentation hplane clause hdegree).vertexCount :=
  Fin.cast (discShape_vertexCount presentation hplane clause hdegree).symm
    (Fin.natAdd (presentation.vertexCount - 1) vertex)

/-- Surviving host vertices occupy the first block. At the removed
vertex the total map uses a harmless cell-root default, never used by
an edge-transport premise. -/
private noncomputable def discHostMap
    (hdegree : presentation.arity clause = 3)
    (vertex : Fin presentation.vertexCount) :
    Fin (discShape presentation hplane clause hdegree).vertexCount :=
  if hne : vertex = clause then
    discCellMap presentation hplane clause hdegree (0 : Fin 11)
  else
    Fin.cast (discShape_vertexCount presentation hplane clause hdegree).symm
      (Fin.castAdd oneInThreeClauseOpenShape.vertexCount
        (presentation.toShapeCode.survivingVertexEquiv clause
          ⟨vertex, hne⟩))

private theorem discHostMap_ne (hdegree : presentation.arity clause = 3)
    (vertex : Fin presentation.vertexCount) (hne : vertex ≠ clause) :
    discHostMap presentation hplane clause hdegree vertex =
      Fin.cast (discShape_vertexCount presentation hplane clause hdegree).symm
        (Fin.castAdd oneInThreeClauseOpenShape.vertexCount
          (presentation.toShapeCode.survivingVertexEquiv clause
            ⟨vertex, hne⟩)) := by
  simp [discHostMap, hne]

private theorem discShape_positive (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    ∀ vertex : Fin (discShape presentation hplane clause hdegree).vertexCount,
      0 < (discShape presentation hplane clause hdegree).arity vertex := by
  intro vertex
  let raw : Fin ((presentation.vertexCount - 1) + 11) :=
    Fin.cast (discShape_vertexCount presentation hplane clause hdegree) vertex
  have hvertex : vertex = Fin.cast
      (discShape_vertexCount presentation hplane clause hdegree).symm raw := by
    simp [raw]
  rw [hvertex]
  induction raw using Fin.addCases with
  | left survivor =>
      have harity :=
        presentation.toShapeCode.substituteReversedBoundary_arity_survivor
          (presentation.toShapeCode_wellFormed hplane.1) clause
          oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree) survivor
      change (discShape presentation hplane clause hdegree).arity
        (Fin.cast (discShape_vertexCount presentation hplane clause hdegree).symm
          (Fin.castAdd 11 survivor)) = _ at harity
      rw [harity]
      exact hpositive _
  | right cellVertex =>
      have harity :=
        presentation.toShapeCode.substituteReversedBoundary_arity_gadget
          (presentation.toShapeCode_wellFormed hplane.1) clause
          oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree) cellVertex
      change (discShape presentation hplane clause hdegree).arity
        (Fin.cast (discShape_vertexCount presentation hplane clause hdegree).symm
          (Fin.natAdd (presentation.vertexCount - 1) cellVertex)) = _ at harity
      rw [harity]
      exact oneInThreeClauseOpenShape_arity_positive cellVertex

private theorem disc_hostStep (hdegree : presentation.arity clause = 3)
    (first second : Fin presentation.vertexCount)
    (hfirst : first ≠ clause) (hsecond : second ≠ clause)
    (hstep : presentation.PhysicalVertexStep first second) :
    PhysicalVertexStep (discShape presentation hplane clause hdegree)
      (discHostMap presentation hplane clause hdegree first)
      (discHostMap presentation hplane clause hdegree second) := by
  obtain ⟨firstPort, secondPort, hpair⟩ :=
    (presentation.physicalVertexStep_iff_toShapeCode hplane.1
      first second).1 hstep
  let host := presentation.toShapeCode
  let gadget := oneInThreeClauseOpenShape
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  let hgadget := oneInThreeClauseOpenShape_wellFormed
  let hinterface := discInterface presentation clause hdegree
  have hout := host.substituteReversedBoundary_hostEdge
    hhost clause gadget hgadget hinterface
    first second hfirst hsecond firstPort secondPort hpair
  rw [discHostMap_ne presentation hplane clause hdegree first hfirst,
    discHostMap_ne presentation hplane clause hdegree second hsecond]
  refine ⟨Fin.cast
    (host.substituteReversedBoundary_arity_original hhost clause
      gadget hgadget hinterface first hfirst).symm firstPort,
    Fin.cast
    (host.substituteReversedBoundary_arity_original hhost clause
      gadget hgadget hinterface second hsecond).symm secondPort, ?_⟩
  exact hout

private theorem disc_cellStep (hdegree : presentation.arity clause = 3)
    (first second : Fin oneInThreeClauseOpenShape.vertexCount)
    (hstep : PhysicalVertexStep oneInThreeClauseOpenShape first second) :
    PhysicalVertexStep (discShape presentation hplane clause hdegree)
      (discCellMap presentation hplane clause hdegree first)
      (discCellMap presentation hplane clause hdegree second) := by
  obtain ⟨firstPort, secondPort, hpair⟩ := hstep
  let host := presentation.toShapeCode
  let gadget := oneInThreeClauseOpenShape
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  let hgadget := oneInThreeClauseOpenShape_wellFormed
  let hinterface := discInterface presentation clause hdegree
  have hout := host.substituteReversedBoundary_gadgetEdge
    hhost clause gadget hgadget hinterface
    first second firstPort secondPort hpair
  refine ⟨Fin.cast
    (host.substituteReversedBoundary_arity_gadget hhost clause
      gadget hgadget hinterface first).symm firstPort,
    Fin.cast
    (host.substituteReversedBoundary_arity_gadget hhost clause
      gadget hgadget hinterface second).symm secondPort, ?_⟩
  exact hout

private theorem disc_crossStep (hdegree : presentation.arity clause = 3)
    (boundary : Fin presentation.vertexCount)
    (hboundary : boundary ≠ clause)
    (hstep : SymmetricStep presentation.PhysicalVertexStep boundary clause) :
    ∃ cellVertex : Fin oneInThreeClauseOpenShape.vertexCount,
      PhysicalVertexStep (discShape presentation hplane clause hdegree)
        (discHostMap presentation hplane clause hdegree boundary)
        (discCellMap presentation hplane clause hdegree cellVertex) := by
  have horiented : presentation.PhysicalVertexStep clause boundary := by
    rcases hstep with hforward | hbackward
    · exact presentation.physicalVertexStep_symm hplane.1 hforward
    · exact hbackward
  obtain ⟨interfacePort, hostPort, hhostFar⟩ :=
    (presentation.physicalVertexStep_iff_toShapeCode hplane.1
      clause boundary).1 horiented
  let host := presentation.toShapeCode
  let gadget := oneInThreeClauseOpenShape
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  let hgadget := oneInThreeClauseOpenShape_wellFormed
  let hinterface := discInterface presentation clause hdegree
  obtain ⟨cellVertex, cellPort, hgadgetFar⟩ :=
    oneInThreeOpen_boundary_far_port
      (Fin.rev (Fin.cast hinterface.symm interfacePort))
  have hout := host.substituteReversedBoundary_crossEdge
    hhost clause gadget hgadget hinterface
    interfacePort boundary hboundary hostPort
    cellVertex cellPort hhostFar hgadgetFar
  refine ⟨cellVertex, ?_⟩
  rw [discHostMap_ne presentation hplane clause hdegree boundary hboundary]
  exact ⟨Fin.cast
      (host.substituteReversedBoundary_arity_original hhost clause
        gadget hgadget hinterface boundary hboundary).symm hostPort,
    Fin.cast
      (host.substituteReversedBoundary_arity_gadget hhost clause
        gadget hgadget hinterface cellVertex).symm cellPort,
    hout⟩

private theorem disc_vertex_coverage (hdegree : presentation.arity clause = 3) :
    ∀ output : Fin (discShape presentation hplane clause hdegree).vertexCount,
      (∃ hostVertex : Fin presentation.vertexCount,
        hostVertex ≠ clause ∧
        discHostMap presentation hplane clause hdegree hostVertex = output) ∨
      (∃ cellVertex : Fin oneInThreeClauseOpenShape.vertexCount,
        discCellMap presentation hplane clause hdegree cellVertex = output) := by
  intro output
  let raw : Fin ((presentation.vertexCount - 1) + 11) :=
    Fin.cast (discShape_vertexCount presentation hplane clause hdegree) output
  have houtput : output = Fin.cast
      (discShape_vertexCount presentation hplane clause hdegree).symm raw := by
    simp [raw]
  rw [houtput]
  induction raw using Fin.addCases with
  | left survivor =>
      let hostVertex :=
        (presentation.toShapeCode.survivingVertexEquiv clause).symm survivor
      refine Or.inl ⟨hostVertex.val, hostVertex.property, ?_⟩
      rw [discHostMap_ne presentation hplane clause hdegree
        hostVertex.val hostVertex.property]
      have hsurvivor :
          (presentation.toShapeCode.survivingVertexEquiv clause)
            ⟨hostVertex.val, hostVertex.property⟩ = survivor := by
        change (presentation.toShapeCode.survivingVertexEquiv clause)
          ((presentation.toShapeCode.survivingVertexEquiv clause).symm survivor) =
            survivor
        exact Equiv.apply_symm_apply _ _
      rw [hsurvivor]
      rfl
  | right cellVertex =>
      exact Or.inr ⟨cellVertex, rfl⟩

private theorem discShape_connected (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    ∀ first second : Fin (discShape presentation hplane clause hdegree).vertexCount,
      Relation.EqvGen
        (PhysicalVertexStep (discShape presentation hplane clause hdegree))
        first second := by
  refine eqvGen_connected_of_vertex_replacement
    presentation.PhysicalVertexStep
    (PhysicalVertexStep oneInThreeClauseOpenShape)
    (PhysicalVertexStep (discShape presentation hplane clause hdegree))
    clause (0 : Fin 11)
    (discHostMap presentation hplane clause hdegree)
    (discCellMap presentation hplane clause hdegree)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro vertex
    exact presentation.physicalVertex_connected_of_positive_arity
      hplane.1 hplane.2.2.1 vertex clause
      (hpositive vertex) (hpositive clause)
  · intro vertex
    exact oneInThreeOpenPhysicalVertex_connected vertex (0 : Fin 11)
  · intro first second hfirst hsecond hstep
    rcases hstep with hforward | hbackward
    · exact Relation.EqvGen.rel _ _
        (disc_hostStep presentation hplane clause hdegree
          first second hfirst hsecond hforward)
    · exact (Relation.EqvGen.rel _ _
        (disc_hostStep presentation hplane clause hdegree
          second first hsecond hfirst hbackward)).symm
  · intro first second hstep
    exact Relation.EqvGen.rel _ _
      (disc_cellStep presentation hplane clause hdegree
        first second hstep)
  · intro boundary hboundary hstep
    obtain ⟨cellVertex, hcross⟩ :=
      disc_crossStep presentation hplane clause hdegree
        boundary hboundary hstep
    exact ⟨cellVertex, Relation.EqvGen.rel _ _ hcross⟩
  · exact disc_vertex_coverage presentation hplane clause hdegree

/-- Replacing a degree-three vertex by the physical open clause cell
preserves connectivity of the internal physical-vertex graph, provided
the old ordered presentation lists no zero-arity vertices. -/
theorem oneInThreeClauseDiscPhysicalVertex_connected
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    ∀ first second : Fin
      (insertOneInThreeClauseDisc presentation hplane clause hdegree).vertexCount,
      Relation.EqvGen
        (PhysicalVertexStep
          (insertOneInThreeClauseDisc presentation hplane clause hdegree))
        first second := by
  exact discShape_connected presentation hplane clause hdegree hpositive

/-- The physical replacement produces a connected official map. The
positive-arity condition rules out empty rows in the supplied ordered
presentation, which have no actual darts in the host map. -/
theorem oneInThreeClauseDiscMap_connected
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    (oneInThreeClauseDiscMap presentation hplane clause hdegree).Connected := by
  exact canonicalMap_connected_of_physicalVertexConnected
    (insertOneInThreeClauseDisc presentation hplane clause hdegree)
    (insertOneInThreeClauseDisc_wellFormed
      presentation hplane clause hdegree)
    (insertOneInThreeClauseDisc_sizes
      presentation hplane clause hdegree).2.2
    (discShape_positive presentation hplane clause hdegree hpositive)
    (oneInThreeClauseDiscPhysicalVertex_connected
      presentation hplane clause hdegree hpositive)

/-- The ordered clause-disc insertion is an actual official planar
Potts query under the same explicit occupied-vertex condition. -/
noncomputable def oneInThreeClauseDiscInputOfPositiveArity
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    PlanarPottsInput :=
  oneInThreeClauseDiscInput presentation hplane clause hdegree
    (oneInThreeClauseDiscMap_connected
      presentation hplane clause hdegree hpositive)

theorem oneInThreeClauseDiscInputOfPositiveArity_wordLength_le
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    (encodePlanarPottsInput
      (oneInThreeClauseDiscInputOfPositiveArity
        presentation hplane clause hdegree hpositive)).length ≤
      2 * ((encodePlanarPottsInput
        (⟨code, hplane⟩ : PlanarPottsInput)).length + 35) ^ 2 + 4 :=
  oneInThreeClauseDiscInput_wordLength_le
    presentation hplane clause hdegree
    (oneInThreeClauseDiscMap_connected
      presentation hplane clause hdegree hpositive)

end Undec.Core.Holant.Problem
