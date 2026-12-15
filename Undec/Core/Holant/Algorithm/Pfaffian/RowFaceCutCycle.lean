module

public import Undec.Core.Holant.Algorithm.Pfaffian.PermutationOrbitParity
public import Undec.Core.Holant.Algorithm.Pfaffian.RowVertexComponentCorrespondence
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphCutRank

/-!
# A face cut is a primal cycle

For a row-labelled rotation system, mark each face with a mod-two bit
and select a row when its two incident faces have different bits. At
every vertex orbit the selected rows have even incidence. This is the
finite-map boundary-of-boundary identity, valid for loops, parallel
rows, and arbitrary genus.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

omit [Fintype E] in
/-- The face across a dart is the face reached after vertex rotation
on that dart. -/
theorem faceSource_left_eq_faceTarget
    (hpair : Function.Involutive system.right)
    (dart : E × Fin 2) :
    faceSource system (system.left dart) = faceTarget system dart := by
  have hsame : (system.left * system.right).SameCycle
      (system.right dart) (system.left dart) := by
    refine ⟨1, ?_⟩
    simp [Equiv.Perm.mul_apply, hpair dart]
  exact (Quotient.sound hsame).symm

/-- The row set crossing a mod-two face cut, represented as a vector
in the labelled edge space. -/
def faceCutVector
    (faceBit : FaceOrbit system → ZMod 2) (row : E) : ZMod 2 :=
  faceBit (rowFaceSource system row) +
    faceBit (rowFaceTarget system row)

/-- The rotation-system face cut is the generic finite-graph cut map
for the row-indexed dual graph. -/
theorem faceCutVector_eq_endpointCutMap
    (faceBit : FaceOrbit system → ZMod 2) :
    faceCutVector system faceBit =
      endpointCutMap (rowFaceSource system) (rowFaceTarget system) faceBit := by
  funext row
  exact (endpointCutMap_apply _ _ faceBit row).symm

/-- A cut of face orbits has even incidence at every vertex orbit. -/
theorem faceCutVector_primalParity_zero
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (faceBit : FaceOrbit system → ZMod 2) :
    edgeParityMap (rowVertexSource system) (rowVertexTarget system)
      (faceCutVector system faceBit) = 0 := by
  classical
  have hpair : Function.Involutive system.right :=
    rowPairing_involutive system hflag
  funext vertex
  let faceValue : E × Fin 2 → ZMod 2 :=
    fun dart => faceBit (faceSource system dart)
  have htwo (value : Fin 2 → ZMod 2) :
      (∑ flag : Fin 2, value flag) = value 0 + value 1 := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  have hrow (row : E) :
      endpointIncidence (rowVertexSource system) (rowVertexTarget system)
          vertex row * faceCutVector system faceBit row =
        ∑ flag : Fin 2,
          if vertexOrbitOfDart system (row, flag) = vertex then
            faceValue (row, flag) + faceValue (system.left (row, flag))
          else 0 := by
    have hface0 : faceValue (system.left (row, 0)) =
        faceValue (row, 1) := by
      simp only [faceValue, faceSource_left_eq_faceTarget system hpair,
        faceTarget, hflag]
      rfl
    have hface1 : faceValue (system.left (row, 1)) =
        faceValue (row, 0) := by
      simp only [faceValue, faceSource_left_eq_faceTarget system hpair,
        faceTarget, hflag]
      rfl
    change ((if rowVertexSource system row = vertex then 1 else 0) +
        (if rowVertexTarget system row = vertex then 1 else 0)) *
        faceCutVector system faceBit row = _
    rw [htwo]
    simp only [rowVertexSource, rowVertexTarget, hface0, hface1]
    by_cases hsource : vertexOrbitOfDart system (row, 0) = vertex <;>
      by_cases htarget : vertexOrbitOfDart system (row, 1) = vertex <;>
        simp [faceCutVector, faceValue, faceSource, rowFaceSource,
          rowFaceTarget, faceTarget, hflag, hsource, htarget,
          CharTwo.add_self_eq_zero, add_comm]
  change (∑ row : E,
    endpointIncidence (rowVertexSource system) (rowVertexTarget system)
      vertex row * faceCutVector system faceBit row) = 0
  calc
    (∑ row : E,
        endpointIncidence (rowVertexSource system) (rowVertexTarget system)
          vertex row * faceCutVector system faceBit row) =
      ∑ dart : E × Fin 2,
        if vertexOrbitOfDart system dart = vertex then
          faceValue dart + faceValue (system.left dart) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro row _
      exact hrow row
    _ = 0 := sum_successorDifference_on_orbit_eq_zero
      system.left vertex faceValue

end
end Undec.Core.Holant.Algorithm.Pfaffian
