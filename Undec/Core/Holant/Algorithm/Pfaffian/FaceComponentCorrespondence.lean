module

public import Undec.Core.Holant.Algorithm.Pfaffian.FaceRowParity
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphComponentParity
public import Undec.Core.Holant.Source.GeneratedComponentProductOrbit

/-!
# Components of darts and adjacent faces

For an involutive edge pairing, two darts belong to the same generated
graph component exactly when their face orbits lie in the same
face-adjacency component. The converse direction also holds without
the involution hypothesis. This is the connectivity bridge needed to
apply componentwise incidence equations to a rotation system.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open scoped Classical

noncomputable section

variable {α : Type*} [Finite α]

/-- Equal face orbits imply connectivity of the underlying darts. -/
theorem dartConnected_of_faceSource_eq
    (system : PermutationSystem α) {first second : α}
    (hface : faceSource system first = faceSource system second) :
    system.Connected first second := by
  have hsame : (system.left * system.right).SameCycle first second :=
    Quotient.exact hface
  exact system.connected_of_mul_sameCycle hsame

omit [Finite α] in
/-- The chosen representative of a face belongs to that face. -/
theorem faceSource_out
    (system : PermutationSystem α) (face : FaceOrbit system) :
    faceSource system (Quotient.out face) = face :=
  Quotient.out_eq face

/-- A face-adjacency path connects the chosen dart representatives of
its endpoints in the original two-permutation system. -/
theorem dartConnected_of_faceEdgeConnected
    (system : PermutationSystem α)
    {first second : FaceOrbit system}
    (hfaces : Relation.EqvGen
      (EndpointStep (faceSource system) (faceTarget system))
      first second) :
    system.Connected (Quotient.out first) (Quotient.out second) := by
  induction hfaces with
  | rel first second hstep =>
      obtain ⟨dart, hsource, htarget⟩ := hstep
      have hfirst : system.Connected (Quotient.out first) dart :=
        dartConnected_of_faceSource_eq system
          ((faceSource_out system first).trans hsource.symm)
      have hmiddle : system.Connected dart (system.right dart) :=
        Relation.EqvGen.rel _ _ (Or.inr rfl)
      have hlast : system.Connected (system.right dart)
          (Quotient.out second) :=
        dartConnected_of_faceSource_eq system
          (htarget.trans (faceSource_out system second).symm)
      exact Relation.EqvGen.trans _ _ _ hfirst
        (Relation.EqvGen.trans _ _ _ hmiddle hlast)
  | refl face => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Dart connectivity and face-adjacency connectivity give the same
component partition when the edge pairing is involutive. -/
theorem faceEdgeConnected_iff_dartConnected
    (system : PermutationSystem α)
    (hpair : Function.Involutive system.right)
    (first second : α) :
    Relation.EqvGen
      (EndpointStep (faceSource system) (faceTarget system))
      (faceSource system first) (faceSource system second) ↔
      system.Connected first second := by
  constructor
  · intro hfaces
    have hfirst : system.Connected first
        (Quotient.out (faceSource system first)) :=
      dartConnected_of_faceSource_eq system
        (faceSource_out system (faceSource system first)).symm
    have hmiddle := dartConnected_of_faceEdgeConnected system hfaces
    have hlast : system.Connected
        (Quotient.out (faceSource system second)) second :=
      dartConnected_of_faceSource_eq system
        (faceSource_out system (faceSource system second))
    exact Relation.EqvGen.trans _ _ _ hfirst
      (Relation.EqvGen.trans _ _ _ hmiddle hlast)
  · exact faceConnected_of_dartConnected system hpair

variable {E : Type*} [Fintype E]

omit [Fintype E] in
/-- A path across edge rows is also a path across their flag-zero darts. -/
theorem faceConnected_of_rowFaceConnected
    (system : PermutationSystem (E × Fin 2))
    {first second : FaceOrbit system}
    (hfaces : Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      first second) :
    Relation.EqvGen
      (EndpointStep (faceSource system) (faceTarget system))
      first second := by
  induction hfaces with
  | rel first second hstep =>
      obtain ⟨row, hsource, htarget⟩ := hstep
      exact Relation.EqvGen.rel _ _ ⟨(row, 0), hsource, htarget⟩
  | refl face => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

omit [Fintype E] in
/-- When the pairing exchanges each row's two flags, dart-level face
steps and row-level face steps generate the same face components. -/
theorem rowFaceConnected_iff_faceConnected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (first second : FaceOrbit system) :
    Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      first second ↔
    Relation.EqvGen
      (EndpointStep (faceSource system) (faceTarget system))
      first second := by
  constructor
  · exact faceConnected_of_rowFaceConnected system
  · intro hfaces
    induction hfaces with
    | rel first second hstep =>
        exact rowFaceConnected_of_dartFaceStep system hflag hstep
    | refl face => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The face-adjacency components indexed by edge rows are precisely
the generated graph components of the row/flag rotation system. -/
theorem rowFaceConnected_iff_dartConnected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (first second : E × Fin 2) :
    Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      (faceSource system first) (faceSource system second) ↔
    system.Connected first second := by
  rw [rowFaceConnected_iff_faceConnected system hflag]
  exact faceEdgeConnected_iff_dartConnected system
    (rowPairing_involutive system hflag) first second

/-- Quotienting faces by row-edge adjacency gives the same component
set as quotienting darts by rotation and edge pairing. -/
noncomputable def rowFaceComponentEquivDartComponent
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag)) :
    EndpointComponent (rowFaceSource system) (rowFaceTarget system) ≃
      system.ComponentQuotient where
  toFun := Quotient.lift
    (fun face : FaceOrbit system =>
      (Quotient.mk _ (Quotient.out face) : system.ComponentQuotient))
    (by
      intro first second hfaces
      change Relation.EqvGen
        (EndpointStep (rowFaceSource system) (rowFaceTarget system))
        first second at hfaces
      apply Quotient.sound
      apply (rowFaceConnected_iff_dartConnected system hflag
        (Quotient.out first) (Quotient.out second)).mp
      simpa only [faceSource_out] using hfaces)
  invFun := Quotient.lift
    (fun dart : E × Fin 2 =>
      endpointComponent (rowFaceSource system) (rowFaceTarget system)
        (faceSource system dart))
    (by
      intro first second hdarts
      apply Quotient.sound
      exact (rowFaceConnected_iff_dartConnected system hflag
        first second).mpr hdarts)
  left_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro face
    apply Quotient.sound
    change Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      (faceSource system (Quotient.out face)) face
    rw [faceSource_out]
    exact Relation.EqvGen.refl _
  right_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro dart
    apply Quotient.sound
    apply (rowFaceConnected_iff_dartConnected system hflag
      (Quotient.out (faceSource system dart)) dart).mp
    rw [faceSource_out]
    exact Relation.EqvGen.refl _

end
end Undec.Core.Holant.Algorithm.Pfaffian
