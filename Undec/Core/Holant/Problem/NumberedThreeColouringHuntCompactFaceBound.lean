module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPhysicalMarkedReturn
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortFaceCard

/-!
# Distinct finite compact face cycles of the physical Hunt grid

The actual valid cell-port return restricts the raw four-port packet
permutation. Its square, diagonal triangle, and exterior orbit
representatives therefore stay distinct for every width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntPortPacket

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def graphHuntFaceRepresentative
    (graph : NumberedThreeColouringGraph)
    (hwidth : 2 ≤ graph.vertexCount)
    (face : FaceIndex graph.vertexCount) :
    HuntValidPort graph := by
  let port := finiteFaceRepresentative graph.vertexCount hwidth face
  exact ⟨port.val,
    (halfMatrixCells_mem_iff graph.vertexCount
      port.val.1.1 port.val.1.2).mpr port.property⟩

theorem graphHuntFaceRepresentative_orbit_injective
    (graph : NumberedThreeColouringGraph)
    (hwidth : 2 ≤ graph.vertexCount) :
    Function.Injective (fun face : FaceIndex graph.vertexCount =>
      (⟦graphHuntFaceRepresentative graph hwidth face⟧ :
        OrbitQuotient (graphHuntValidFinalReturn graph))) := by
  intro first second heq
  have hcycle : (graphHuntValidFinalReturn graph).SameCycle
      (graphHuntFaceRepresentative graph hwidth first)
      (graphHuntFaceRepresentative graph hwidth second) :=
    Quotient.exact heq
  have hinvariant (port : Port) :
      (finalPortReturn graph.vertexCount port).1 ∈
        halfMatrixCells graph.vertexCount ↔
      port.1 ∈ halfMatrixCells graph.vertexCount := by
    exact ((halfMatrixCells_mem_iff graph.vertexCount
      (finalPortReturn graph.vertexCount port).1.1
      (finalPortReturn graph.vertexCount port).1.2).trans
        (finalPortReturn_valid_iff graph.vertexCount port)).trans
          (halfMatrixCells_mem_iff graph.vertexCount
            port.1.1 port.1.2).symm
  have hsub : graphHuntValidFinalReturn graph =
      (finalPortReturn graph.vertexCount).subtypePerm hinvariant := by
    ext port
    apply Subtype.ext
    exact (graphHuntValidFinalReturn_raw graph port).symm
  rw [hsub] at hcycle
  have hraw : (finalPortReturn graph.vertexCount).SameCycle
      (graphHuntFaceRepresentative graph hwidth first).val
      (graphHuntFaceRepresentative graph hwidth second).val :=
    Equiv.Perm.sameCycle_subtypePerm.mp hcycle
  have hfaces := faceRepresentative_orbit_injective graph.vertexCount
    (Quotient.sound hraw)
  exact hfaces

theorem graphHuntExpectedFaces_le_compactOrbits
    (graph : NumberedThreeColouringGraph)
    (hwidth : 2 ≤ graph.vertexCount) :
    Fintype.card (FaceIndex graph.vertexCount) ≤
      orbitCount (graphHuntValidFinalReturn graph) := by
  classical
  have hcard := Nat.card_le_card_of_injective
    (fun face : FaceIndex graph.vertexCount =>
      (⟦graphHuntFaceRepresentative graph hwidth face⟧ :
        OrbitQuotient (graphHuntValidFinalReturn graph)))
    (graphHuntFaceRepresentative_orbit_injective graph hwidth)
  rw [card_orbitQuotient] at hcard
  simpa only [Nat.card_eq_fintype_card] using hcard

end Undec.Core.Holant.Problem
