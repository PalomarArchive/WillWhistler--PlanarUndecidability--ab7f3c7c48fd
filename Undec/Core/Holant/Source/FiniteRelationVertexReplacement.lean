module

public import Undec.Core.Holant.Source.FiniteRelationRootDeletion
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Connectivity after replacing a graph vertex by a connected cell

This relation-level theorem records the exact resources needed for a
vertex-disc replacement to preserve connectivity: surviving host edges,
internal cell edges, at least one cross edge from every host component
meeting the removed vertex, and coverage of the output vertices by the
two blocks. It does not assert that a particular shape-code substitution
satisfies those resources.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {Host Cell Output : Type*}
    (hostStep : Host → Host → Prop)
    (cellStep : Cell → Cell → Prop)
    (outputStep : Output → Output → Prop)
    (removed : Host)
    (cellRoot : Cell)
    (hostMap : Host → Output)
    (cellMap : Cell → Output)

/-- The host-minus-vertex components and the connected replacement
cell together generate a connected output relation. -/
theorem eqvGen_connected_of_vertex_replacement
    (hhost : ∀ vertex : Host,
      Relation.EqvGen hostStep vertex removed)
    (hcell : ∀ vertex : Cell,
      Relation.EqvGen cellStep vertex cellRoot)
    (hhostEdges : ∀ first second : Host,
      first ≠ removed → second ≠ removed →
      SymmetricStep hostStep first second →
        Relation.EqvGen outputStep
          (hostMap first) (hostMap second))
    (hcellEdges : ∀ first second : Cell,
      cellStep first second →
        Relation.EqvGen outputStep
          (cellMap first) (cellMap second))
    (hcross : ∀ boundary : Host,
      boundary ≠ removed →
      SymmetricStep hostStep boundary removed →
        ∃ cellVertex : Cell,
          Relation.EqvGen outputStep
            (hostMap boundary) (cellMap cellVertex))
    (hcover : ∀ output : Output,
      (∃ hostVertex : Host,
        hostVertex ≠ removed ∧
        hostMap hostVertex = output) ∨
      (∃ cellVertex : Cell,
        cellMap cellVertex = output)) :
    ∀ first second : Output,
      Relation.EqvGen outputStep first second := by
  have hcellLift (vertex : Cell) :
      Relation.EqvGen outputStep
        (cellMap vertex) (cellMap cellRoot) :=
    Undec.Core.Holant.Source.Permutation.eqvGen_map_of_rel
      cellMap (fun a b hab => hcellEdges a b hab) (hcell vertex)
  have hhostLift : ∀ first second : Host,
      Relation.ReflTransGen
        (AvoidingRootStep hostStep removed) first second →
      Relation.EqvGen outputStep
        (hostMap first) (hostMap second) := by
    intro first second hwalk
    induction hwalk with
    | refl => exact Relation.EqvGen.refl _
    | @tail middle last hbefore hstep ih =>
        exact Relation.EqvGen.trans _ _ _ ih
          (hhostEdges middle last hstep.2.1 hstep.2.2 hstep.1)
  have hhostToCell : ∀ vertex : Host, vertex ≠ removed →
      Relation.EqvGen outputStep
        (hostMap vertex) (cellMap cellRoot) := by
    intro vertex hne
    obtain ⟨boundary, hboundary, hedge, hbefore⟩ :=
      exists_boundary_of_eqvGen_root hne (hhost vertex)
    obtain ⟨cellVertex, hjoin⟩ :=
      hcross boundary hboundary hedge
    exact Relation.EqvGen.trans _ _ _
      (hhostLift vertex boundary hbefore)
      (Relation.EqvGen.trans _ _ _ hjoin
        (hcellLift cellVertex))
  have htoRoot (vertex : Output) :
      Relation.EqvGen outputStep
        vertex (cellMap cellRoot) := by
    rcases hcover vertex with
      ⟨hostVertex, hne, rfl⟩ |
      ⟨cellVertex, rfl⟩
    · exact hhostToCell hostVertex hne
    · exact hcellLift cellVertex
  intro first second
  exact Relation.EqvGen.trans first (cellMap cellRoot) second
    (htoRoot first) (htoRoot second).symm

end Undec.Core.Holant.Source
