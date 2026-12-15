module

public import Undec.Core.Holant.Algorithm.Pfaffian.FaceDualParity

/-!
# One parity variable per edge row

A graph rotation may be presented on `edge rows × Fin 2`, with pairing
swapping the two flags of each row. The face-adjacency graph indexed by
all darts then has the same generated connectivity as the graph indexed
by rows. Thus the face parity solver can choose one flip per edge row.

This is the indexing convention of the matching Holant graph map. The
target face parity and its relation to Pfaffian signs are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- Face on flag zero of a labelled edge row. -/
def rowFaceSource (system : PermutationSystem (E × Fin 2))
    (row : E) : FaceOrbit system :=
  faceSource system (row, 0)

/-- Face on flag one of a labelled edge row. -/
def rowFaceTarget (system : PermutationSystem (E × Fin 2))
    (row : E) : FaceOrbit system :=
  faceTarget system (row, 0)

omit [Fintype E] in
/-- The opposite flag has the target face of flag zero. -/
theorem faceSource_flag_one
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (row : E) :
    faceSource system (row, 1) = rowFaceTarget system row := by
  change (⟦(row, 1)⟧ : FaceOrbit system) =
    ⟦system.right (row, 0)⟧
  rw [hflag row 0]
  rfl

omit [Fintype E] in
/-- The target face of the opposite flag is the source face of flag zero. -/
theorem faceTarget_flag_one
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (row : E) :
    faceTarget system (row, 1) = rowFaceSource system row := by
  simp [faceTarget, rowFaceSource, faceSource, hflag]

omit [Fintype E] in
/-- Flag swapping is an involution. -/
theorem rowPairing_involutive
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag)) :
    Function.Involutive system.right := by
  rintro ⟨row, flag⟩
  simp [hflag, Equiv.swap_apply_self]

omit [Fintype E] in
/-- A face step across either flag of a dart is a row-edge step,
possibly read in reverse. -/
theorem rowFaceConnected_of_dartFaceStep
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    {first second : FaceOrbit system}
    (hstep : EndpointStep (faceSource system) (faceTarget system)
      first second) :
    Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      first second := by
  obtain ⟨⟨row, flag⟩, hsource, htarget⟩ := hstep
  fin_cases flag
  · change rowFaceSource system row = first at hsource
    change rowFaceTarget system row = second at htarget
    subst first
    subst second
    exact Relation.EqvGen.rel _ _ ⟨row, rfl, rfl⟩
  · change faceSource system (row, 1) = first at hsource
    change faceTarget system (row, 1) = second at htarget
    rw [faceSource_flag_one system hflag] at hsource
    rw [faceTarget_flag_one system hflag] at htarget
    subst first
    subst second
    exact (Relation.EqvGen.rel _ _
      (show EndpointStep (rowFaceSource system)
        (rowFaceTarget system)
        (rowFaceSource system row) (rowFaceTarget system row) from
          ⟨row, rfl, rfl⟩)).symm

omit [Fintype E] in
/-- Connected dart rotation gives a connected face graph with exactly
one edge index per original row. -/
theorem rowFaceOrbit_connected
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hconnected : ∀ first second : E × Fin 2,
      system.Connected first second)
    (first second : FaceOrbit system) :
    Relation.EqvGen
      (EndpointStep (rowFaceSource system) (rowFaceTarget system))
      first second := by
  have hface := faceOrbit_connected system
    (rowPairing_involutive system hflag) hconnected first second
  induction hface with
  | rel first second hstep =>
      exact rowFaceConnected_of_dartFaceStep system hflag hstep
  | refl face =>
      exact Relation.EqvGen.refl face
  | symm first second _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans first middle last _ _ ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Every zero-total face-parity equation on a connected row-labelled
rotation system has a solution with one bit per edge row. -/
theorem rowFaceParity_exists
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hconnected : ∀ first second : E × Fin 2,
      system.Connected first second)
    (parity : FaceOrbit system → ZMod 2)
    (hsum : ∑ face, parity face = 0) :
    ∃ flip : E → ZMod 2,
      edgeParityMap (rowFaceSource system) (rowFaceTarget system)
        flip = parity := by
  exact edgeParityMap_surjective_onto_zeroSum
    (rowFaceSource system) (rowFaceTarget system)
    (rowFaceOrbit_connected system hflag hconnected) parity hsum

end
end Undec.Core.Holant.Algorithm.Pfaffian
