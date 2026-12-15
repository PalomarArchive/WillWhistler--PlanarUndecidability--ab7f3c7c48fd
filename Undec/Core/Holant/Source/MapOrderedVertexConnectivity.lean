module

public import Undec.Core.Holant.Source.MapOrderedShapePresentation
public import Undec.Core.Holant.Source.MapComponentReachability
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Vertex connectivity in an ordered map presentation

The official map's `Connected` predicate is about darts and their
rotation/pairing walks. An ordered presentation also exposes its
vertices and physical edges. Every rotation step stays at one vertex;
every pairing step follows one physical edge. Hence dart connectivity
projects to connectivity of all vertices occupied by darts.

Zero-arity vertices have no dart representative, so this theorem does
not assert their connectivity.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapOrderedShapePresentation

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)

/-- The vertex containing a dart of the closed ordered map. -/
def vertexOf (dart : Fin code.dartCount) :
    Fin presentation.vertexCount :=
  (presentation.flagEquiv.symm dart).1

@[simp] theorem vertexOf_flagEquiv
    (vertex : Fin presentation.vertexCount)
    (port : Fin (presentation.arity vertex)) :
    presentation.vertexOf (presentation.flagEquiv ⟨vertex, port⟩) =
      vertex := by
  simp [vertexOf]

/-- A genuine paired edge between two ordered vertices. -/
def PhysicalVertexStep
    (first second : Fin presentation.vertexCount) : Prop :=
  ∃ dart : Fin code.dartCount,
    presentation.vertexOf dart = first ∧
    presentation.vertexOf (code.pairing dart) = second

/-- Rotation in an ordered presentation changes only the local port,
not its vertex. -/
theorem vertexOf_rotation (dart : Fin code.dartCount) :
    presentation.vertexOf (code.rotation dart) =
      presentation.vertexOf dart := by
  let slot := presentation.flagEquiv.symm dart
  have hdart : presentation.flagEquiv slot = dart :=
    presentation.flagEquiv.apply_symm_apply dart
  rw [← hdart, presentation.rotation_port]
  simp only [vertexOf, Equiv.symm_apply_apply]
  rfl

/-- Each generating dart step projects to either an unchanged vertex
or one actual physical edge. -/
theorem vertexOf_componentStep
    (first second : Fin code.dartCount)
    (hstep : code.ComponentStep first second) :
    Relation.EqvGen presentation.PhysicalVertexStep
      (presentation.vertexOf first)
      (presentation.vertexOf second) := by
  rcases hstep with hrotation | hpairing
  · subst second
    rw [presentation.vertexOf_rotation]
    exact Relation.EqvGen.refl _
  · subst second
    exact Relation.EqvGen.rel _ _ ⟨first, rfl, rfl⟩

/-- Any two dart-occupied vertices of a connected map are connected
by actual physical edges in its ordered presentation. -/
theorem physicalVertex_connected_of_map_connected
    (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (first second : Fin code.dartCount) :
    Relation.EqvGen presentation.PhysicalVertexStep
      (presentation.vertexOf first)
      (presentation.vertexOf second) := by
  have hwalk : Relation.EqvGen code.ComponentStep first second :=
    (code.mem_reachableFrom_iff_eqvGen hwell first second).1
      (hconnected first second)
  exact Undec.Core.Holant.Source.Permutation.eqvGen_map_of_rel
    presentation.vertexOf
    (fun a b hab => presentation.vertexOf_componentStep a b hab)
    hwalk

/-- The corresponding statement for any two vertices with nonempty
port lists. This explicitly excludes isolated zero-arity vertices. -/
theorem physicalVertex_connected_of_positive_arity
    (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (first second : Fin presentation.vertexCount)
    (hfirst : 0 < presentation.arity first)
    (hsecond : 0 < presentation.arity second) :
    Relation.EqvGen presentation.PhysicalVertexStep first second := by
  let firstPort : Fin (presentation.arity first) := ⟨0, hfirst⟩
  let secondPort : Fin (presentation.arity second) := ⟨0, hsecond⟩
  have hwalk := presentation.physicalVertex_connected_of_map_connected
    hwell hconnected
    (presentation.flagEquiv ⟨first, firstPort⟩)
    (presentation.flagEquiv ⟨second, secondPort⟩)
  simpa only [presentation.vertexOf_flagEquiv] using hwalk

end Undec.Core.Holant.Source.MapOrderedShapePresentation
