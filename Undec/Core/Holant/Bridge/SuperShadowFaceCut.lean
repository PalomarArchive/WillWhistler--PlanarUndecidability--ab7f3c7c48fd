module

public import Undec.Core.Holant.Core.SuperKoszulPolar
public import Undec.Core.Holant.Algorithm.Pfaffian.RowPlanarComponentCycleCutDuality

/-!
# Face-cut reduction of the planar Koszul obligation

On a plane rotation system, finite cycle-cut duality represents every
even-incidence edge vector as a cut of face orbits. Bilinearity then
reduces vanishing of the Koszul polar form to the pairs of elementary
single-face cuts. The latter is a local geometric sign identity.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Source Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

/-- The cut vector obtained by marking one face. -/
def unitFaceCut {e : ℕ}
    (source target : Fin e → Face) (face : Face) :
    Fin e → ZMod 2 :=
  endpointCutMap source target (Pi.single face 1)

/-- An edge belongs to the one-face boundary exactly when its two
incident face labels differ in whether they equal the marked face. -/
theorem unitFaceCut_apply {e : ℕ}
    (source target : Fin e → Face)
    (face : Face) (edge : Fin e) :
    unitFaceCut source target face edge =
      (if source edge = face then (1 : ZMod 2) else 0) +
        (if target edge = face then (1 : ZMod 2) else 0) := by
  rw [unitFaceCut, endpointCutMap_apply]
  simp only [Pi.single_apply]

private theorem faceBits_eq_sum_single (bits : Face → ZMod 2) :
    bits = ∑ face : Face, bits face • Pi.single face 1 := by
  have hterm (face : Face) :
      bits face • Pi.single face (1 : ZMod 2) =
        Pi.single face (bits face) := by
    rw [← Pi.single_smul]
    simp
  simpa only [hterm] using
    (LinearMap.sum_single_apply
      (fun _ : Face => ZMod 2) bits).symm

/-- Any binary face cut is a sum of elementary one-face cuts, with
coefficients equal to the face marking. -/
theorem endpointCutMap_eq_sum_unitFaceCut {e : ℕ}
    (source target : Fin e → Face)
    (bits : Face → ZMod 2) :
    endpointCutMap source target bits =
      ∑ face : Face, bits face • unitFaceCut source target face := by
  conv_lhs => rw [faceBits_eq_sum_single bits]
  simp only [map_sum, map_smul, unitFaceCut]

/-- Pairwise orthogonality of elementary face cuts implies
orthogonality of arbitrary face cuts. This step uses only the algebra
of the explicit Koszul polar form, not planarity. -/
theorem faceCutPolar_zero_of_unitFaceCuts
    (code : RawCode)
    (source target : Fin code.edgeCount → Face)
    (hunit : ∀ first second : Face,
      koszulPolar code
        (unitFaceCut source target first)
        (unitFaceCut source target second) = 0)
    (first second : Face → ZMod 2) :
    koszulPolar code
      (endpointCutMap source target first)
      (endpointCutMap source target second) = 0 := by
  rw [endpointCutMap_eq_sum_unitFaceCut,
    endpointCutMap_eq_sum_unitFaceCut,
    koszulPolar_sum_left]
  apply Finset.sum_eq_zero
  intro face _
  rw [koszulPolar_smul_left, koszulPolar_sum_right]
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro other _
  rw [koszulPolar_smul_right, hunit face other]
  simp

/-- A marked single-face boundary has even incidence at every vertex,
including for nonplanar rotation systems. The only bridge assumption
identifies that vertex incidence with the code's row-parity equations. -/
theorem unitFaceCut_mem_evenEdgeFlows
    (code : RawCode)
    (system : PermutationSystem
      (Fin code.edgeCount × Fin 2))
    (hflag : ∀ edge flag,
      system.right (edge, flag) =
        (edge, Equiv.swap 0 1 flag))
    (hvertex : evenEdgeFlows code =
      LinearMap.ker
        (edgeParityMap (rowVertexSource system)
          (rowVertexTarget system)))
    (face : FaceOrbit system) :
    unitFaceCut (rowFaceSource system)
      (rowFaceTarget system) face ∈ evenEdgeFlows code := by
  rw [hvertex]
  change edgeParityMap (rowVertexSource system)
    (rowVertexTarget system)
      (endpointCutMap (rowFaceSource system)
        (rowFaceTarget system) (Pi.single face 1)) = 0
  rw [← faceCutVector_eq_endpointCutMap]
  exact faceCutVector_primalParity_zero system hflag _

/-- The precise route from the existing componentwise planar
cycle-cut theorem to additivity of the super sign. Two interfaces
remain explicit: identifying the code's row-parity equations with
rotation-system vertex incidence, and the local one-face-cut sign law.
-/
theorem koszulAdditive_of_planarFaceCutUnitLaw
    (code : RawCode)
    (system : PermutationSystem
      (Fin code.edgeCount × Fin 2))
    (hflag : ∀ edge flag,
      system.right (edge, flag) =
        (edge, Equiv.swap 0 1 flag))
    (hEuler : Fintype.card (OrbitQuotient system.left) +
        Fintype.card (FaceOrbit system) =
          code.edgeCount +
            2 * Fintype.card system.ComponentQuotient)
    (hvertex : evenEdgeFlows code =
      LinearMap.ker
        (edgeParityMap (rowVertexSource system)
          (rowVertexTarget system)))
    (hunit : ∀ first second : FaceOrbit system,
      koszulPolar code
        (unitFaceCut (rowFaceSource system)
          (rowFaceTarget system) first)
        (unitFaceCut (rowFaceSource system)
          (rowFaceTarget system) second) = 0) :
    KoszulAdditiveOnEvenFlows code := by
  have hEuler' : Fintype.card (OrbitQuotient system.left) +
      Fintype.card (FaceOrbit system) =
        Fintype.card (Fin code.edgeCount) +
          2 * Fintype.card system.ComponentQuotient := by
    simpa using hEuler
  apply (koszulAdditive_iff_polarVanishes code).2
  intro first second
  have hfirst : first.val ∈ LinearMap.range
      (endpointCutMap (rowFaceSource system)
        (rowFaceTarget system)) := by
    rw [rowFaceCutRange_eq_vertexCycleKernel_of_componentEuler
      system hflag hEuler']
    rw [← hvertex]
    exact first.property
  have hsecond : second.val ∈ LinearMap.range
      (endpointCutMap (rowFaceSource system)
        (rowFaceTarget system)) := by
    rw [rowFaceCutRange_eq_vertexCycleKernel_of_componentEuler
      system hflag hEuler']
    rw [← hvertex]
    exact second.property
  obtain ⟨firstBits, hfirstBits⟩ := hfirst
  obtain ⟨secondBits, hsecondBits⟩ := hsecond
  rw [← hfirstBits, ← hsecondBits]
  exact faceCutPolar_zero_of_unitFaceCuts code
    (rowFaceSource system) (rowFaceTarget system)
    hunit firstBits secondBits

end
end Undec.Core.Holant.Bridge
