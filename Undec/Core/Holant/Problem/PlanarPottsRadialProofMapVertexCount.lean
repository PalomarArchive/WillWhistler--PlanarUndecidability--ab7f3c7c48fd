module

public import Undec.Core.Holant.Problem.PlanarPottsRadialProofMapCode
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# Vertex count of the proof-side full radial tile

The typed rotation keeps each vertex label fixed and cycles its
three incident darts. Each boundary leaf is its own one-dart orbit.
This is independent of the still-open face-orbit count.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

def radialTileDartVertex {k : ℕ} :
    RadialTileDart k → RadialTileVertexLabel k ⊕ RadialBoundaryPort k
  | .inl (label, _) => .inl label
  | .inr port => .inr port

theorem radialTileDartVertex_rotation (k : ℕ)
    (dart : RadialTileDart k) :
    radialTileDartVertex (radialTileRotation k dart) =
      radialTileDartVertex dart := by
  rcases dart with ⟨label, mode⟩ | port <;>
    rfl

theorem radialTileRotation_sameCycle_main (k : ℕ)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (radialTileRotation k).SameCycle
      (.inl (label, 0)) (.inl (label, mode)) := by
  cases hside : radialTileRedSide label
  · fin_cases mode
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      simp [radialTileRotation, radialTileLocalRotate, hside]
    · refine ⟨2, ?_⟩
      simp [zpow_ofNat, pow_succ', Equiv.Perm.mul_apply,
        radialTileRotation, radialTileLocalRotate, hside]
  · fin_cases mode
    · exact ⟨0, rfl⟩
    · refine ⟨2, ?_⟩
      simp [zpow_ofNat, pow_succ', Equiv.Perm.mul_apply,
        radialTileRotation, radialTileLocalRotate, hside]
    · refine ⟨1, ?_⟩
      simp [radialTileRotation, radialTileLocalRotate, hside]

/-- The rotation orbits of the typed map are exactly the labelled
main vertices and the separate boundary leaves. -/
noncomputable def radialTileRotationOrbitEquiv (k : ℕ) :
    OrbitQuotient (radialTileRotation k) ≃
      RadialTileVertexLabel k ⊕ RadialBoundaryPort k where
  toFun := Quotient.lift radialTileDartVertex (by
    intro first second hsame
    exact colouring_eq_of_sameCycle (radialTileRotation k)
      radialTileDartVertex
      (radialTileDartVertex_rotation k) hsame)
  invFun
    | .inl label => ⟦.inl (label, 0)⟧
    | .inr port => ⟦.inr port⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    rcases dart with ⟨label, mode⟩ | port
    · exact Quotient.sound
        (radialTileRotation_sameCycle_main k label mode)
    · rfl
  right_inv := by
    intro label
    rcases label with label | port <;>
      rfl

/-- Exact vertex and edge counts of the proof-side full tile. The
face count and plane certificate remain independent obligations. -/
theorem radialTileProofMapCode_vertexCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).vertexCount =
      4 * k * k + 4 * k := by
  classical
  let code := radialTileProofMapCode k hk
  let e := radialTileDartEquivFin k
  have hintertwines (dart : RadialTileDart k) :
      e (radialTileRotation k dart) =
        code.rotationPermutation
          (radialTileProofMapCode_wellFormed k hk)
          (e dart) := by
    exact (radialTileProofMapCode_rotation_encode k hk dart).symm
  have hconj := orbitCount_conj_equiv e hintertwines
  calc
    code.vertexCount = orbitCount
        (code.rotationPermutation
          (radialTileProofMapCode_wellFormed k hk)) :=
      code.vertexCount_eq_orbitCount _
    _ = orbitCount (radialTileRotation k) := hconj.symm
    _ = Fintype.card
        (OrbitQuotient (radialTileRotation k)) := by
      rw [← card_orbitQuotient, Nat.card_eq_fintype_card]
    _ = Fintype.card
        (RadialTileVertexLabel k ⊕ RadialBoundaryPort k) :=
      Fintype.card_congr (radialTileRotationOrbitEquiv k)
    _ = 4 * k * k + 4 * k := by
      simp only [Fintype.card_sum]
      simp [RadialBoundaryPort, RadialRedSite]
      have hpred : k - 1 + 1 = k := by omega
      nlinarith

theorem radialTileProofMapCode_edgeCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).edgeCount =
      6 * k * k + 2 * k := by
  rw [MapCode.edgeCount, radialTileProofMapCode_dartCount]
  calc
    (12 * k * k + 4 * k) / 2 =
        ((6 * k * k + 2 * k) * 2) / 2 := by
      congr 1
      ring
    _ = 6 * k * k + 2 * k := by simp

end Undec.Core.Holant.Problem
