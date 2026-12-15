module

public import Undec.Core.Holant.Algorithm.Pfaffian.RowFaceCutCycle
public import Undec.Core.Holant.Algorithm.Pfaffian.FinitePlanarComponentCycleCutDuality
public import Undec.Core.Holant.Algorithm.Pfaffian.FaceComponentCorrespondence
public import Undec.Core.Holant.Algorithm.Pfaffian.RowVertexComponentCorrespondence

/-!
# Cycle-cut duality on a componentwise planar row/flag system

The vertex and face endpoint graphs of a row/flag system have exactly
the generated dart components. Therefore the disconnected finite
rank theorem applies under the usual componentwise Euler count.
No root row or connectedness hypothesis is needed.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Every vertex-even row vector is a face cut in a componentwise
plane row/flag system, including isolated components and parallel
rows. -/
theorem rowFaceCutRange_eq_vertexCycleKernel_of_componentEuler
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hEuler : Fintype.card (OrbitQuotient system.left) +
      Fintype.card (FaceOrbit system) =
        Fintype.card E +
          2 * Fintype.card system.ComponentQuotient) :
    LinearMap.range
        (endpointCutMap (rowFaceSource system) (rowFaceTarget system)) =
      LinearMap.ker
        (edgeParityMap (rowVertexSource system)
          (rowVertexTarget system)) := by
  have hvertexComponents :
      Fintype.card
        (EndpointComponent (rowVertexSource system)
          (rowVertexTarget system)) =
        Fintype.card system.ComponentQuotient :=
    Fintype.card_congr
      (rowVertexComponentEquivDartComponent system hflag)
  have hfaceComponents :
      Fintype.card
        (EndpointComponent (rowFaceSource system)
          (rowFaceTarget system)) =
        Fintype.card system.ComponentQuotient :=
    Fintype.card_congr
      (rowFaceComponentEquivDartComponent system hflag)
  apply faceCutRange_eq_vertexCycleKernel_of_componentEuler
    (rowVertexSource system) (rowVertexTarget system)
    (rowFaceSource system) (rowFaceTarget system)
  · exact hvertexComponents.trans hfaceComponents.symm
  · intro faceBit
    rw [← faceCutVector_eq_endpointCutMap system faceBit]
    exact faceCutVector_primalParity_zero system hflag faceBit
  · rw [hvertexComponents]
    exact hEuler

/-- Every even-incidence row vector of a componentwise plane
row/flag map comes from a face marking. -/
theorem row_exists_faceBits_for_vertexCycle_of_componentEuler
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hEuler : Fintype.card (OrbitQuotient system.left) +
      Fintype.card (FaceOrbit system) =
        Fintype.card E +
          2 * Fintype.card system.ComponentQuotient)
    (edgeBit : E → ZMod 2)
    (hcycle : edgeParityMap (rowVertexSource system)
      (rowVertexTarget system) edgeBit = 0) :
    ∃ faceBit : FaceOrbit system → ZMod 2,
      endpointCutMap (rowFaceSource system) (rowFaceTarget system)
        faceBit = edgeBit := by
  have hrange : edgeBit ∈ LinearMap.range
      (endpointCutMap (rowFaceSource system) (rowFaceTarget system)) := by
    rw [rowFaceCutRange_eq_vertexCycleKernel_of_componentEuler
      system hflag hEuler]
    exact hcycle
  exact hrange

end
end Undec.Core.Holant.Algorithm.Pfaffian
