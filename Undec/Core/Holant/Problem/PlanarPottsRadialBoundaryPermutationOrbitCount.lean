module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPermutationAllK
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Mathlib.Tactic
/-!
# All-width radial boundary cycles

The completed port boundary permutation splits into source vertex cycles,
source face cycles, and one two-cycle for each interior layer and source dart.
The calculation allows loops and bridges in the source map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
private def radialWidthPortEquiv {D : Type*} (k : ℕ) (hk : 0 < k) :
    ((D × Fin k) × Bool) ≃
      (D ⊕ D) ⊕ ((D × Fin (k - 1)) × Bool) where
  toFun
    | ((dart, index), false) =>
        if hzero : index.val = 0 then .inl (.inl dart)
        else .inr ((dart, ⟨index.val - 1, by omega⟩), false)
    | ((dart, index), true) =>
        if hlast : index.val = k - 1 then .inl (.inr dart)
        else .inr ((dart, ⟨index.val, by omega⟩), true)
  invFun
    | .inl (.inl dart) => ((dart, ⟨0, hk⟩), false)
    | .inl (.inr dart) => ((dart, ⟨k - 1, by omega⟩), true)
    | .inr ((dart, index), false) =>
        ((dart, ⟨index.val + 1, by omega⟩), false)
    | .inr ((dart, index), true) =>
        ((dart, ⟨index.val, by omega⟩), true)
  left_inv := by
    rintro ⟨⟨dart, index⟩, side⟩
    cases side
    · by_cases hzero : index.val = 0
      · simp [hzero]
        apply Fin.ext
        exact hzero.symm
      · simp [hzero]
        apply Fin.ext
        simp
        omega
    · by_cases hlast : index.val = k - 1
      · simp [hlast]
        apply Fin.ext
        exact hlast.symm
      · simp [hlast]
  right_inv := by
    intro point
    rcases point with (dart | dart) | ⟨⟨dart, index⟩, side⟩
    · simp
    · simp
    · cases side
      · simp
      · simp
        omega
open Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Source
open Equiv Equiv.Perm

private theorem radialOneLayerMatching_orbitCount
    {D : Type*} [Fintype D] [DecidableEq D]
    (rotation : Equiv.Perm D) :
    orbitCount (radialOneLayerMatching rotation) = Fintype.card D := by
  have hconj : orbitCount (radialOneLayerMatching rotation) =
      orbitCount (BipartiteDegreeTwo.crossPairing rotation) :=
    orbitCount_conj_equiv radialOneLayerPortEquiv (by
      rintro ⟨dart, side⟩
      cases side <;> rfl)
  rw [hconj]
  have h := BipartiteDegreeTwo.faceOrbitCount_eq
    rotation (1 : Equiv.Perm D) (1 : Equiv.Perm D)
  have hidentity :
      (BipartiteDegreeTwo.compressedSystem rotation
        (1 : Equiv.Perm D) (1 : Equiv.Perm D)).left *
      (BipartiteDegreeTwo.compressedSystem rotation
        (1 : Equiv.Perm D) (1 : Equiv.Perm D)).right = 1 := by
    ext dart
    simp [BipartiteDegreeTwo.compressedSystem,
      BipartiteDegreeTwo.compressedPairing]
  rw [hidentity, orbitCount_one] at h
  simpa [BipartiteDegreeTwo.system] using h

private def radialWidthNormalPerm {D : Type*}
    (rotation pairing : Equiv.Perm D) (k : ℕ) :
    Equiv.Perm ((D ⊕ D) ⊕ ((D × Fin (k - 1)) × Bool)) :=
  Equiv.Perm.sumCongr
    (Equiv.Perm.sumCongr rotation.symm (rotation * pairing))
    (radialOneLayerMatching
      (Equiv.prodCongr rotation (1 : Equiv.Perm (Fin (k - 1)))))

private theorem radialWidthNormalPerm_orbitCount
    {D : Type*} [Fintype D] [DecidableEq D]
    (rotation pairing : Equiv.Perm D) (k : ℕ) :
    orbitCount (radialWidthNormalPerm rotation pairing k) =
      orbitCount rotation + orbitCount (rotation * pairing) +
        Fintype.card D * (k - 1) := by
  rw [radialWidthNormalPerm, orbitCount_sumCongr,
    orbitCount_sumCongr, radialOneLayerMatching_orbitCount]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [show rotation.symm = rotation⁻¹ from rfl, orbitCount_inv]

private theorem radialWidthPortEquiv_bottom
    {D : Type*} (k : ℕ) (hk : 0 < k) (dart : D) :
    radialWidthPortEquiv k hk ((dart, ⟨0,hk⟩), false) =
      Sum.inl (Sum.inl dart) := rfl

private theorem radialWidthPortEquiv_top
    {D : Type*} (k : ℕ) (hk : 0 < k) (dart : D) :
    radialWidthPortEquiv k hk ((dart, ⟨k-1,by omega⟩), true) =
      Sum.inl (Sum.inr dart) := by
  simp [radialWidthPortEquiv]

private theorem radialWidthPortEquiv_leftInterior
    {D : Type*} (k : ℕ) (hk : 0 < k)
    (dart : D) (index : Fin (k - 1)) :
    radialWidthPortEquiv k hk
        ((dart, ⟨index.val+1,by omega⟩), false) =
      Sum.inr ((dart,index),false) := by
  simp [radialWidthPortEquiv]

private theorem radialWidthPortEquiv_rightInterior
    {D : Type*} (k : ℕ) (hk : 0 < k)
    (dart : D) (index : Fin (k - 1)) :
    radialWidthPortEquiv k hk
        ((dart, ⟨index.val,by omega⟩), true) =
      Sum.inr ((dart,index),true) := by
  simp [radialWidthPortEquiv]
  omega

private theorem radialWidthPortEquiv_conj_of_actions
    {D : Type*} (k : ℕ) (hk : 0 < k)
    (rotation pairing : Equiv.Perm D)
    (face : Equiv.Perm ((D × Fin k) × Bool))
    (hbottom : ∀ dart,
      face ((dart, ⟨0,hk⟩),false) =
        ((rotation.symm dart, ⟨0,hk⟩),false))
    (htop : ∀ dart,
      face ((dart, ⟨k-1,by omega⟩),true) =
        (((rotation * pairing) dart, ⟨k-1,by omega⟩),true))
    (hright : ∀ dart (index : Fin (k-1)),
      face ((dart, ⟨index.val,by omega⟩),true) =
        ((rotation.symm dart, ⟨index.val+1,by omega⟩),false))
    (hleft : ∀ dart (index : Fin (k-1)),
      face ((dart, ⟨index.val+1,by omega⟩),false) =
        ((rotation dart, ⟨index.val,by omega⟩),true))
    (point : (D × Fin k) × Bool) :
    radialWidthPortEquiv k hk (face point) =
      radialWidthNormalPerm rotation pairing k
        (radialWidthPortEquiv k hk point) := by
  rcases point with ⟨⟨dart,index⟩,side⟩
  cases side
  · by_cases hzero : index.val=0
    · have hidx : index = ⟨0,hk⟩ := Fin.ext hzero
      subst index
      rw [hbottom, radialWidthPortEquiv_bottom,
        radialWidthPortEquiv_bottom]
      rfl
    · let j : Fin (k-1) := ⟨index.val-1,by omega⟩
      have hidx : index = ⟨j.val+1,by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [hidx, hleft, radialWidthPortEquiv_leftInterior,
        radialWidthPortEquiv_rightInterior]
      rfl
  · by_cases hlast : index.val=k-1
    · have hidx : index = ⟨k-1,by omega⟩ := Fin.ext hlast
      rw [hidx, htop, radialWidthPortEquiv_top,
        radialWidthPortEquiv_top]
      rfl
    · let j : Fin (k-1) := ⟨index.val,by omega⟩
      have hidx : index = ⟨j.val,by omega⟩ := rfl
      rw [hidx, hright, radialWidthPortEquiv_rightInterior,
        radialWidthPortEquiv_leftInterior]
      rfl

/-- The compact matched boundary has source vertex and face cycles,
plus one cycle per source dart and interior width layer. -/
theorem radialIndexedMatchedBoundary_orbitCount
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialIndexedPortPairing code hwell k *
      radialIndexedBoundaryNext code hwell k) =
      code.vertexCount + code.faceCount + code.dartCount * (k - 1) := by
  let rotation := code.rotationPermutation hwell
  let pairing := code.pairingPermutation hwell
  let face := radialIndexedPortPairing code hwell k *
    radialIndexedBoundaryNext code hwell k
  have hconj := orbitCount_conj_equiv
    (radialWidthPortEquiv k hk)
    (radialWidthPortEquiv_conj_of_actions k hk rotation pairing face
      (radialIndexedMatchedBoundary_bottom_left code hwell k hk)
      (radialIndexedMatchedBoundary_top_right code hwell k hk)
      (radialIndexedMatchedBoundary_right_interior code hwell k hk)
      (radialIndexedMatchedBoundary_left_interior code hwell k hk))
  rw [code.vertexCount_eq_orbitCount hwell,
    code.faceCount_eq_orbitCount hwell]
  have hface : code.facePermutation hwell =
      code.rotationPermutation hwell * code.pairingPermutation hwell := by
    ext dart
    rfl
  rw [hface]
  simpa [rotation, pairing, face, Fintype.card_fin] using
    hconj.trans (radialWidthNormalPerm_orbitCount rotation pairing k)

/-- For a connected plane source, the compact boundary cycle count
is determined by its edge count and radial width. -/
theorem radialIndexedMatchedBoundary_orbitCount_of_plane
    (code : Undec.Core.Holant.Source.MapCode) (hplane : code.IsPlane)
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialIndexedPortPairing code hplane.1 k *
      radialIndexedBoundaryNext code hplane.1 k) =
      2 + code.edgeCount * (2 * k - 1) := by
  rw [radialIndexedMatchedBoundary_orbitCount code hplane.1 k hk,
    Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      code hplane.1]
  have heuler := hplane.2.2.2
  unfold Undec.Core.Holant.Source.MapCode.eulerCharacteristic at heuler
  have hk1 : k - 1 + 1 = k := by omega
  have htwo : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [htwo]
  nlinarith

end Undec.Core.Holant.Problem
