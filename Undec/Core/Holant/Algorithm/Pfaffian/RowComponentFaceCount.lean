module

public import Undec.Core.Holant.Algorithm.Pfaffian.RowComponentEdgeCount

/-!
# Faces within one rotation component

The face-orbit count of a restricted row/flag rotation system is the
number of original faces in the corresponding face-adjacency component.
Together with the labelled-row edge count, componentwise Euler parity
becomes a count statement in the original face and edge index types.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- The generated dart component associated with a face. -/
def dartComponentOfFace
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (face : FaceOrbit system) : system.ComponentQuotient :=
  rowFaceComponentEquivDartComponent system hflag
    (endpointComponent (rowFaceSource system) (rowFaceTarget system) face)

/-- A face and any dart on that face give the same generated component. -/
theorem dartComponentOfFace_source
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (dart : E × Fin 2) :
    dartComponentOfFace system hflag (faceSource system dart) =
      (Quotient.mk _ dart : system.ComponentQuotient) := by
  change (Quotient.mk _ (Quotient.out (faceSource system dart)) :
    system.ComponentQuotient) = Quotient.mk _ dart
  apply Quotient.sound
  exact dartConnected_of_faceSource_eq system
    (faceSource_out system (faceSource system dart))

/-- Restricted face orbits count the full faces mapped to that dart
component. -/
theorem componentFace_orbitCount_eq_faceCard
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    orbitCount
      (system.componentLeft component * system.componentRight component) =
      Fintype.card {face : FaceOrbit system //
        dartComponentOfFace system hflag face = component} := by
  rw [system.componentFace_orbitCount_eq_card_orbits]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro face
  refine Quotient.inductionOn face ?_
  intro dart
  rw [orbitProperty_mk]
  change system.componentOrbitPredicate component dart ↔
    dartComponentOfFace system hflag (faceSource system dart) = component
  rw [dartComponentOfFace_source]
  rfl

/-- If a component has even vertex-orbit count, then its original
face count and labelled-edge-row count have the same parity. -/
theorem even_faceCard_add_edgeRows_of_even_vertices
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient)
    (hvertices : Even (orbitCount (system.componentLeft component))) :
    Even (Fintype.card {face : FaceOrbit system //
        dartComponentOfFace system hflag face = component} +
      Fintype.card (ComponentEdgeRows system component)) := by
  have hpair : Function.Involutive system.right :=
    rowPairing_involutive system hflag
  have h := system.component_even_faces_add_edges_of_even_vertices
    component hpair hvertices
  rw [componentFace_orbitCount_eq_faceCard system hflag component,
    componentRight_support_half_eq_edgeRows system hflag component] at h
  exact h

/-- The same componentwise Euler parity also gives the converse:
face count plus labelled edge count is even only if the local number
of vertex orbits is even. -/
theorem even_vertices_of_even_faceCard_add_edgeRows
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient)
    (hfaces : Even (Fintype.card {face : FaceOrbit system //
        dartComponentOfFace system hflag face = component} +
      Fintype.card (ComponentEdgeRows system component))) :
    Even (orbitCount (system.componentLeft component)) := by
  have hpair : Function.Involutive system.right :=
    rowPairing_involutive system hflag
  have hEuler := system.componentEulerExpression_even component hpair
  rw [componentFace_orbitCount_eq_faceCard system hflag component,
    componentRight_support_half_eq_edgeRows system hflag component] at hEuler
  obtain ⟨halfEuler, hEuler⟩ := hEuler
  obtain ⟨halfFaces, hFaces⟩ := hfaces
  refine ⟨orbitCount (system.componentLeft component) / 2, ?_⟩
  omega

/-- The parity test for the face-orientation target is exactly the
parity of the vertices in the same generated component. -/
theorem even_faceCard_add_edgeRows_iff_even_vertices
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    Even (Fintype.card {face : FaceOrbit system //
        dartComponentOfFace system hflag face = component} +
      Fintype.card (ComponentEdgeRows system component)) ↔
      Even (orbitCount (system.componentLeft component)) := by
  constructor
  · exact even_vertices_of_even_faceCard_add_edgeRows system hflag component
  · exact even_faceCard_add_edgeRows_of_even_vertices system hflag component

end
end Undec.Core.Holant.Algorithm.Pfaffian
