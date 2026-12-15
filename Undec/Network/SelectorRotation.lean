module

public import Undec.Network.CapAttachment
public import Undec.Core.Holant.Source.MapVertexDartTransfer

/-! The rotation for local closures of selecting legs. -/

@[expose] public section

namespace Undec.Network

open Undec.Core.Holant.Source

/-- Give each of the two sides its own cyclic order on the same edge numbers. -/
def sideRotation {n : ℕ} (left right : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Bool) where
  toFun a := (if a.2 then right a.1 else left a.1, a.2)
  invFun a := (if a.2 then right.symm a.1 else left.symm a.1, a.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> simp
  right_inv := by rintro ⟨e, b⟩; cases b <;> simp

/-- The numbered map of the original undivided bundle, before splitting off any selecting rows. -/
def fullBundleMap (c : Code) : MapCode :=
  Undec.Core.Holant.Bridge.toMapCode c.toHolant
    (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm)

private def bundleEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin n × Bool) where
  toFun
    | .inl d => (d, false)
    | .inr d => (d, true)
  invFun d := if d.2 then .inr d.1 else .inl d.1
  left_inv := by rintro (d | d) <;> rfl
  right_inv := by rintro ⟨d, b⟩; cases b <;> rfl

private theorem fullBundleMap_wellFormed (c : Code) : (fullBundleMap c).WellFormed :=
  Undec.Core.Holant.Bridge.toMapCode_wellFormed c.toHolant
    (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm)

private def fullBundleMap_iso (c : Code) : (Code.bundleSystem c.edgeCount).Isomorphism
    ((fullBundleMap c).componentPermutationSystem (fullBundleMap_wellFormed c)) := by
  refine ⟨(bundleEquiv c.edgeCount).trans c.dartNumber, ?_, ?_⟩
  · intro d
    rcases d with d | d
    · exact (Undec.Core.Holant.Bridge.toMapCode_rotation_dart c.toHolant
        (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm) (d, false)).symm
    · exact (Undec.Core.Holant.Bridge.toMapCode_rotation_dart c.toHolant
        (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm) (d, true)).symm
  · intro d
    rcases d with d | d
    · exact (Undec.Core.Holant.Bridge.toMapCode_pairing_dart c.toHolant
        (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm) (d, false)).symm
    · exact (Undec.Core.Holant.Bridge.toMapCode_pairing_dart c.toHolant
        (sideRotation (finRotate c.edgeCount) (finRotate c.edgeCount).symm) (d, true)).symm

/-- A left vertex facing one unsplit outer vertex forms a planar parallel bundle. -/
theorem fullBundleMap_planar (c : Code) : (fullBundleMap c).IsPlanar := by
  let map := fullBundleMap c
  let h := fullBundleMap_wellFormed c
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero h).mpr
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount h, ← (fullBundleMap_iso c).eulerPotential_eq]
  exact (Undec.Core.Holant.Bridge.toMapCode_edgeCount c.toHolant _).symm ▸ Code.bundle_euler c.edgeCount

/-- Any two cuts at the undivided outer vertex are in the same vertex cycle. -/
theorem fullBundleMap_sameRight (c : Code) (first second : Fin c.edgeCount) :
    let map := fullBundleMap c
    (map.rotationPermutation (fullBundleMap_planar c).1).SameCycle
      (map.rotation (c.dartNumber (first, true))) (map.rotation (c.dartNumber (second, true))) := by
  let r := finRotate c.edgeCount
  let iso := fullBundleMap_iso c
  have h := (Equiv.Perm.sameCycle_inv (f := r)).mpr
    (SmallPresentationStatements.PermutationCycles.finRotate_sameCycle (r.symm first) (r.symm second))
  have hsum := (Permutation.sameCycle_sumCongr_inr r r⁻¹ (r.symm first) (r.symm second)).mpr h
  have hmap := (Permutation.sameCycle_congr iso.pointEquiv iso.left_commutes
    (Sum.inr (r.symm first)) (Sum.inr (r.symm second))).mp hsum
  change ((fullBundleMap c).componentPermutationSystem (fullBundleMap_wellFormed c)).left.SameCycle
    (iso.pointEquiv ((Code.bundleSystem c.edgeCount).left (.inr first)))
    (iso.pointEquiv ((Code.bundleSystem c.edgeCount).left (.inr second))) at hmap
  rw [iso.left_commutes (.inr first), iso.left_commutes (.inr second)] at hmap
  exact hmap

/-- Compare two fixed-size numbered maps by their actual rotation and pairing tables. -/
theorem mapCode_eq_of_tables {n : ℕ} {r s p q : Fin n → Fin n} (hr : r = s) (hp : p = q) :
    (⟨n, r, p⟩ : MapCode) = ⟨n, s, q⟩ := by subst s; subst q; rfl

end Undec.Network
