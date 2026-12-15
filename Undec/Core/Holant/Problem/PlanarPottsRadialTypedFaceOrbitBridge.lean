module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedBlueReturn
public import Undec.Core.Holant.Problem.PlanarPottsRadialProofMapCode

/-!
# Radial face orbits through the two blue return permutations

Every full-tile face has a blue dart. Face steps preserve its blue
orientation, and the first-return cycle on blue darts reflects the
full face cycle. Thus the outgoing and incoming return permutations
classify the two disjoint kinds of full-tile faces.

The arithmetic cycle counts of those return permutations remain a
separate all-width combinatorial task.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source.Permutation

/-- The outgoing-side predicate is constant on face orbits. -/
theorem radialTileFaceOutProperty_constant
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileDart k)
    (hsame : (radialTileFacePermutation k hk).SameCycle first second) :
    (radialTileFaceOutSide first = true ↔
      radialTileFaceOutSide second = true) := by
  rw [radialTileFaceOutSide_eq_of_sameCycle k hk
    first second hsame]

/-- The incoming-side predicate is constant on face orbits. -/
theorem radialTileFaceInProperty_constant
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileDart k)
    (hsame : (radialTileFacePermutation k hk).SameCycle first second) :
    (radialTileFaceOutSide first = false ↔
      radialTileFaceOutSide second = false) := by
  rw [radialTileFaceOutSide_eq_of_sameCycle k hk
    first second hsame]

/-- Outgoing return cycles are exactly the full-tile face orbits
whose darts lie on the outgoing side of the blue cycle. -/
noncomputable def radialTileOutFaceOrbitEquiv
    (k : ℕ) (hk : 0 < k) :
    OrbitQuotient (radialTileOutBlueReturn k hk) ≃
      {orbit : OrbitQuotient (radialTileFacePermutation k hk) //
        orbitProperty (radialTileFacePermutation k hk)
          (fun dart => radialTileFaceOutSide dart = true)
          (radialTileFaceOutProperty_constant k hk) orbit} :=
  FirstReturnOnEmbedding.orbitQuotientEquivSelected
    (radialTileFacePermutation k hk)
    (radialTileOutBlueReturn k hk)
    (fun label : RadialTileVertexLabel k =>
      (Sum.inl (label, 0) : RadialTileDart k))
    (by intro first second heq; exact
      (Prod.mk.inj (Sum.inl.inj heq)).1)
    (radialTileOutBlueReturn_firstReturn k hk)
    (fun dart => radialTileFaceOutSide dart = true)
    (radialTileFaceOutProperty_constant k hk)
    (by intro; rfl)
    (by
      intro dart hout
      exact radialTileFace_out_orbit_has_blueOut k hk dart hout)

/-- Incoming return cycles are exactly the full-tile face orbits
whose darts lie on the incoming side, including every boundary leaf. -/
noncomputable def radialTileInFaceOrbitEquiv
    (k : ℕ) (hk : 0 < k) :
    OrbitQuotient (radialTileInBlueReturn k hk) ≃
      {orbit : OrbitQuotient (radialTileFacePermutation k hk) //
        orbitProperty (radialTileFacePermutation k hk)
          (fun dart => radialTileFaceOutSide dart = false)
          (radialTileFaceInProperty_constant k hk) orbit} :=
  FirstReturnOnEmbedding.orbitQuotientEquivSelected
    (radialTileFacePermutation k hk)
    (radialTileInBlueReturn k hk)
    (fun label : RadialTileVertexLabel k =>
      (Sum.inl (label, 1) : RadialTileDart k))
    (by intro first second heq; exact
      (Prod.mk.inj (Sum.inl.inj heq)).1)
    (radialTileInBlueReturn_firstReturn k hk)
    (fun dart => radialTileFaceOutSide dart = false)
    (radialTileFaceInProperty_constant k hk)
    (by intro; rfl)
    (by
      intro dart hin
      exact radialTileFace_in_orbit_has_blueIn k hk dart hin)

/-- The numbered full-tile map has exactly as many faces as the two
blue first-return permutations have cycles in total. This is a
semantic all-width reduction of the face-count problem to two
permutations on the `4k²` vertex labels. -/
theorem radialTileProofMapCode_faceCount_eq_returnOrbitCounts
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).faceCount =
      orbitCount (radialTileOutBlueReturn k hk) +
      orbitCount (radialTileInBlueReturn k hk) := by
  classical
  let face := radialTileFacePermutation k hk
  let outProperty : OrbitQuotient face → Prop :=
    orbitProperty face
      (fun dart => radialTileFaceOutSide dart = true)
      (radialTileFaceOutProperty_constant k hk)
  let inProperty : OrbitQuotient face → Prop :=
    orbitProperty face
      (fun dart => radialTileFaceOutSide dart = false)
      (radialTileFaceInProperty_constant k hk)
  have hcomplement (orbit : OrbitQuotient face) :
      (¬outProperty orbit) ↔ inProperty orbit := by
    refine Quotient.inductionOn orbit ?_
    intro dart
    change (¬radialTileFaceOutSide dart = true) ↔
      radialTileFaceOutSide dart = false
    cases radialTileFaceOutSide dart <;> decide
  let complementEquiv :
      {orbit : OrbitQuotient face // ¬outProperty orbit} ≃
      {orbit : OrbitQuotient face // inProperty orbit} :=
    Equiv.subtypeEquiv (Equiv.refl _) hcomplement
  let partitionEquiv : OrbitQuotient face ≃
      {orbit : OrbitQuotient face // outProperty orbit} ⊕
      {orbit : OrbitQuotient face // inProperty orbit} :=
    (Equiv.sumCompl outProperty).symm.trans
      (Equiv.sumCongr (Equiv.refl _) complementEquiv)
  have hpartition : Nat.card (OrbitQuotient face) =
      Nat.card {orbit : OrbitQuotient face // outProperty orbit} +
        Nat.card {orbit : OrbitQuotient face // inProperty orbit} := by
    calc
      Nat.card (OrbitQuotient face) =
          Nat.card
            ({orbit : OrbitQuotient face // outProperty orbit} ⊕
              {orbit : OrbitQuotient face // inProperty orbit}) :=
        Nat.card_congr partitionEquiv
      _ = _ := Nat.card_sum
  have hOut : Nat.card (OrbitQuotient
      (radialTileOutBlueReturn k hk)) =
      Nat.card {orbit : OrbitQuotient face // outProperty orbit} :=
    Nat.card_congr (radialTileOutFaceOrbitEquiv k hk)
  have hIn : Nat.card (OrbitQuotient
      (radialTileInBlueReturn k hk)) =
      Nat.card {orbit : OrbitQuotient face // inProperty orbit} :=
    Nat.card_congr (radialTileInFaceOrbitEquiv k hk)
  let code := radialTileProofMapCode k hk
  let hwell := radialTileProofMapCode_wellFormed k hk
  let e := radialTileDartEquivFin k
  have hintertwines (dart : RadialTileDart k) :
      e (face dart) =
        (code.facePermutation hwell) (e dart) := by
    exact (radialTileProofMapCode_face_encode k hk dart).symm
  have hconj := orbitCount_conj_equiv e hintertwines
  calc
    code.faceCount = orbitCount (code.facePermutation hwell) :=
      code.faceCount_eq_orbitCount hwell
    _ = orbitCount face := hconj.symm
    _ = Nat.card (OrbitQuotient face) :=
      (card_orbitQuotient face).symm
    _ = Nat.card {orbit : OrbitQuotient face // outProperty orbit} +
        Nat.card {orbit : OrbitQuotient face // inProperty orbit} :=
      hpartition
    _ = Nat.card (OrbitQuotient
          (radialTileOutBlueReturn k hk)) +
        Nat.card (OrbitQuotient
          (radialTileInBlueReturn k hk)) := by rw [hOut, hIn]
    _ = orbitCount (radialTileOutBlueReturn k hk) +
        orbitCount (radialTileInBlueReturn k hk) := by
      rw [card_orbitQuotient, card_orbitQuotient]

end Undec.Core.Holant.Problem
