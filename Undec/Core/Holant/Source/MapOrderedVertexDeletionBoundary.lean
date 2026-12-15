module

public import Undec.Core.Holant.Source.MapOrderedVertexConnectivity
public import Undec.Core.Holant.Source.FiniteRelationRootDeletion

/-!
# Every surviving component meets the removed vertex's edge boundary

For a connected official map with an ordered vertex presentation,
delete one positive-arity vertex from the physical vertex graph.
Every other positive-arity vertex still has a walk, avoiding the
deleted vertex, to some physical edge incident with it. This is the
host-side connectivity resource for disc replacement. Actual port
transport through shape excision and gluing is a separate step.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapOrderedShapePresentation

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)

/-- A physical vertex edge can be traversed in either direction by
using the other dart of its fixed-point-free pairing. -/
theorem physicalVertexStep_symm
    (hwell : code.WellFormed)
    {first second : Fin presentation.vertexCount}
    (hstep : presentation.PhysicalVertexStep first second) :
    presentation.PhysicalVertexStep second first := by
  obtain ⟨dart, hfirst, hsecond⟩ := hstep
  refine ⟨code.pairing dart, hsecond, ?_⟩
  simpa only [hwell.2.1 dart] using hfirst

/-- Every oriented physical edge leaving a vertex occurs at one of
that vertex's listed ports. -/
theorem exists_port_of_physicalVertexStep
    {first second : Fin presentation.vertexCount}
    (hstep : presentation.PhysicalVertexStep first second) :
    ∃ port : Fin (presentation.arity first),
      presentation.vertexOf
        (code.pairing (presentation.flagEquiv ⟨first, port⟩)) =
          second := by
  obtain ⟨dart, hfirst, hsecond⟩ := hstep
  generalize hslot : presentation.flagEquiv.symm dart = slot at hfirst
  rcases slot with ⟨vertex, port⟩
  have hvertex : vertex = first := by
    simpa only [vertexOf, hslot] using hfirst
  subst vertex
  refine ⟨port, ?_⟩
  have hdart : presentation.flagEquiv ⟨first, port⟩ = dart := by
    simpa only [hslot] using
      (presentation.flagEquiv.apply_symm_apply dart)
  rw [hdart]
  exact hsecond

/-- Every positive-arity vertex outside a selected vertex belongs to
a surviving component that meets one of the selected vertex's edges. -/
theorem exists_deleted_boundary_of_connected
    (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (removed start : Fin presentation.vertexCount)
    (hremoved : 0 < presentation.arity removed)
    (hstart : 0 < presentation.arity start)
    (hne : start ≠ removed) :
    ∃ boundary : Fin presentation.vertexCount,
      boundary ≠ removed ∧
      Undec.Core.Holant.Source.SymmetricStep
        presentation.PhysicalVertexStep boundary removed ∧
      Relation.ReflTransGen
        (Undec.Core.Holant.Source.AvoidingRootStep
          presentation.PhysicalVertexStep removed)
        start boundary := by
  have hpath := presentation.physicalVertex_connected_of_positive_arity
    hwell hconnected start removed hstart hremoved
  exact Undec.Core.Holant.Source.exists_boundary_of_eqvGen_root hne hpath

/-- The boundary of each surviving component is reached by a
specific ordered port of the deleted vertex. The connector path stays
entirely in the surviving physical vertex graph. -/
theorem exists_deleted_port_of_connected
    (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (removed start : Fin presentation.vertexCount)
    (hremoved : 0 < presentation.arity removed)
    (hstart : 0 < presentation.arity start)
    (hne : start ≠ removed) :
    ∃ (boundary : Fin presentation.vertexCount)
      (port : Fin (presentation.arity removed)),
      boundary ≠ removed ∧
      presentation.vertexOf
        (code.pairing (presentation.flagEquiv ⟨removed, port⟩)) =
          boundary ∧
      Relation.ReflTransGen
        (Undec.Core.Holant.Source.AvoidingRootStep
          presentation.PhysicalVertexStep removed)
        start boundary := by
  obtain ⟨boundary, hboundary, hedge, hwalk⟩ :=
    presentation.exists_deleted_boundary_of_connected
      hwell hconnected removed start hremoved hstart hne
  have horiented :
      presentation.PhysicalVertexStep removed boundary := by
    rcases hedge with hforward | hbackward
    · exact presentation.physicalVertexStep_symm hwell hforward
    · exact hbackward
  obtain ⟨port, hport⟩ :=
    presentation.exists_port_of_physicalVertexStep horiented
  exact ⟨boundary, port, hboundary, hport, hwalk⟩

end Undec.Core.Holant.Source.MapOrderedShapePresentation
