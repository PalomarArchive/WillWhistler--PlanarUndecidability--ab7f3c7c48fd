module

public import Undec.Core.Holant.Algorithm.Pfaffian.RowComponentOddFaceOrientation
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteMatchingComponentParity

/-!
# Vertex and dart components of a row-labelled rotation system

Vertices are rotation orbits. Each edge row joins the orbit of its
flag-zero dart to the orbit of its flag-one dart. Connectivity in this
labelled multigraph is exactly connectivity of darts under rotation
and pairing, including loops and parallel edge rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- The vertex orbit containing a dart. -/
def vertexOrbitOfDart
    (system : PermutationSystem (E × Fin 2))
    (dart : E × Fin 2) : OrbitQuotient system.left := ⟦dart⟧

/-- Vertex orbits at the two flags of a labelled edge row. -/
def rowVertexSource
    (system : PermutationSystem (E × Fin 2))
    (row : E) : OrbitQuotient system.left :=
  vertexOrbitOfDart system (row, 0)

def rowVertexTarget
    (system : PermutationSystem (E × Fin 2))
    (row : E) : OrbitQuotient system.left :=
  vertexOrbitOfDart system (row, 1)

/-- Darts in the same vertex orbit are connected by rotation. -/
theorem dartConnected_of_vertexOrbit_eq
    (system : PermutationSystem (E × Fin 2))
    {first second : E × Fin 2}
    (hvertex : vertexOrbitOfDart system first =
      vertexOrbitOfDart system second) :
    system.Connected first second :=
  system.connected_of_left_sameCycle (Quotient.exact hvertex)

omit [Fintype E] in
/-- The chosen representative of a vertex orbit belongs to it. -/
theorem vertexOrbitOfDart_out
    (system : PermutationSystem (E × Fin 2))
    (vertex : OrbitQuotient system.left) :
    vertexOrbitOfDart system (Quotient.out vertex) = vertex :=
  Quotient.out_eq vertex

omit [Fintype E] in
/-- Crossing one row edge gives a path in the vertex-edge graph. -/
theorem rowVertexConnected_of_pairingStep
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (dart : E × Fin 2) :
    Relation.EqvGen
      (EndpointStep (rowVertexSource system) (rowVertexTarget system))
      (vertexOrbitOfDart system dart)
      (vertexOrbitOfDart system (system.right dart)) := by
  rcases dart with ⟨row, flag⟩
  fin_cases flag
  · rw [hflag]
    exact Relation.EqvGen.rel _ _ ⟨row, rfl, rfl⟩
  · rw [hflag]
    exact (Relation.EqvGen.rel _ _
      (show EndpointStep (rowVertexSource system)
        (rowVertexTarget system)
        (rowVertexSource system row) (rowVertexTarget system row) from
          ⟨row, rfl, rfl⟩)).symm

omit [Fintype E] in
/-- A dart path projects to a path through vertex orbits and edge rows. -/
theorem rowVertexConnected_of_dartConnected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    {first second : E × Fin 2}
    (hconnected : system.Connected first second) :
    Relation.EqvGen
      (EndpointStep (rowVertexSource system) (rowVertexTarget system))
      (vertexOrbitOfDart system first)
      (vertexOrbitOfDart system second) := by
  induction hconnected with
  | rel first second hstep =>
      rcases hstep with hrotation | hpairing
      · change system.left first = second at hrotation
        subst second
        have hsame : system.left.SameCycle first (system.left first) :=
          ⟨1, by simp⟩
        have heq : vertexOrbitOfDart system first =
            vertexOrbitOfDart system (system.left first) :=
          Quotient.sound hsame
        rw [← heq]
        exact Relation.EqvGen.refl _
      · change system.right first = second at hpairing
        subst second
        exact rowVertexConnected_of_pairingStep system hflag first
  | refl dart => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A row-edge path connects the representative darts of its endpoint
vertex orbits. -/
theorem dartConnected_of_rowVertexConnected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    {first second : OrbitQuotient system.left}
    (hvertices : Relation.EqvGen
      (EndpointStep (rowVertexSource system) (rowVertexTarget system))
      first second) :
    system.Connected (Quotient.out first) (Quotient.out second) := by
  induction hvertices with
  | rel first second hstep =>
      obtain ⟨row, hsource, htarget⟩ := hstep
      have hfirst : system.Connected (Quotient.out first) (row, 0) :=
        dartConnected_of_vertexOrbit_eq system
          ((vertexOrbitOfDart_out system first).trans hsource.symm)
      have hmiddle : system.Connected (row, 0) (row, 1) := by
        apply Relation.EqvGen.rel _ _
        right
        change system.right (row, 0) = (row, 1)
        simpa using hflag row 0
      have hlast : system.Connected (row, 1)
          (Quotient.out second) :=
        dartConnected_of_vertexOrbit_eq system
          (htarget.trans (vertexOrbitOfDart_out system second).symm)
      exact Relation.EqvGen.trans _ _ _ hfirst
        (Relation.EqvGen.trans _ _ _ hmiddle hlast)
  | refl vertex => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Row-edge connectivity of vertex orbits is generated dart
connectivity. -/
theorem rowVertexConnected_iff_dartConnected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (first second : E × Fin 2) :
    Relation.EqvGen
      (EndpointStep (rowVertexSource system) (rowVertexTarget system))
      (vertexOrbitOfDart system first)
      (vertexOrbitOfDart system second) ↔
    system.Connected first second := by
  constructor
  · intro hvertices
    have hfirst : system.Connected first
        (Quotient.out (vertexOrbitOfDart system first)) :=
      dartConnected_of_vertexOrbit_eq system
        (vertexOrbitOfDart_out system (vertexOrbitOfDart system first)).symm
    have hmiddle := dartConnected_of_rowVertexConnected
      system hflag hvertices
    have hlast : system.Connected
        (Quotient.out (vertexOrbitOfDart system second)) second :=
      dartConnected_of_vertexOrbit_eq system
        (vertexOrbitOfDart_out system (vertexOrbitOfDart system second))
    exact Relation.EqvGen.trans _ _ _ hfirst
      (Relation.EqvGen.trans _ _ _ hmiddle hlast)
  · exact rowVertexConnected_of_dartConnected system hflag

/-- Vertex components of the row-edge graph and generated dart
components are canonically equivalent. -/
def rowVertexComponentEquivDartComponent
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag)) :
    EndpointComponent (rowVertexSource system) (rowVertexTarget system) ≃
      system.ComponentQuotient where
  toFun := Quotient.lift
    (fun vertex : OrbitQuotient system.left =>
      (Quotient.mk _ (Quotient.out vertex) : system.ComponentQuotient))
    (by
      intro first second hvertices
      change Relation.EqvGen
        (EndpointStep (rowVertexSource system) (rowVertexTarget system))
        first second at hvertices
      apply Quotient.sound
      exact dartConnected_of_rowVertexConnected system hflag hvertices)
  invFun := Quotient.lift
    (fun dart : E × Fin 2 =>
      endpointComponent (rowVertexSource system) (rowVertexTarget system)
        (vertexOrbitOfDart system dart))
    (by
      intro first second hdarts
      apply Quotient.sound
      exact (rowVertexConnected_iff_dartConnected system hflag
        first second).mpr hdarts)
  left_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro vertex
    apply Quotient.sound
    change Relation.EqvGen
      (EndpointStep (rowVertexSource system) (rowVertexTarget system))
      (vertexOrbitOfDart system (Quotient.out vertex)) vertex
    rw [vertexOrbitOfDart_out]
    exact Relation.EqvGen.refl _
  right_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro dart
    apply Quotient.sound
    apply (rowVertexConnected_iff_dartConnected system hflag
      (Quotient.out (vertexOrbitOfDart system dart)) dart).mp
    rw [vertexOrbitOfDart_out]
    exact Relation.EqvGen.refl _

end
end Undec.Core.Holant.Algorithm.Pfaffian
