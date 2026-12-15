module

public import Undec.Core.Holant.Source.MapEulerBound
public import Undec.Core.Holant.Source.DartExpansionSystem
public import Undec.Core.Holant.Source.MapComponentReachability
public import Mathlib.Tactic

/-!
# Global reversal of a finite rotation system

Reversing every vertex's cyclic order, with the edge pairing fixed,
mirrors an oriented combinatorial map. This preserves the generated
components, vertex and face counts, and the connected plane predicate.
The operation needs a supplied well-formed source because the inverse
rotation is exposed through its certified finite permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

noncomputable def reverseRotation (code : MapCode)
    (hwell : code.WellFormed) : MapCode where
  dartCount := code.dartCount
  rotation := (code.rotationPermutation hwell).symm
  pairing := code.pairing

theorem reverseRotation_wellFormed (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).WellFormed := by
  refine ⟨(code.rotationPermutation hwell).symm.bijective, ?_⟩
  exact hwell.2

theorem reverseRotation_pairing (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin code.dartCount) :
    (code.reverseRotation hwell).pairing dart = code.pairing dart :=
  rfl

theorem reverseRotation_rotationPermutation (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).rotationPermutation
        (code.reverseRotation_wellFormed hwell) =
      (code.rotationPermutation hwell).symm := by
  ext dart
  rfl

theorem reverseRotation_pairingPermutation (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).pairingPermutation
        (code.reverseRotation_wellFormed hwell) =
      code.pairingPermutation hwell := by
  ext dart
  rfl

theorem reverseRotation_eqvGen_iff (code : MapCode)
    (hwell : code.WellFormed)
    (source target : Fin code.dartCount) :
    Relation.EqvGen (code.reverseRotation hwell).ComponentStep
        source target ↔
      Relation.EqvGen code.ComponentStep source target := by
  constructor
  · intro hconnected
    induction hconnected with
    | rel first second hstep =>
        rcases hstep with hrotation | hpairing
        · have hback : code.rotation second = first := by
            change (code.rotationPermutation hwell).symm first = second at hrotation
            have h := congrArg (code.rotationPermutation hwell) hrotation
            have h' : first = code.rotationPermutation hwell second := by
              simpa only [Equiv.apply_symm_apply] using h
            simpa only [code.rotationPermutation_apply] using h'.symm
          exact (Relation.EqvGen.rel second first
            (show code.ComponentStep second first from Or.inl hback)).symm
        · exact Relation.EqvGen.rel first second
            (show code.ComponentStep first second from Or.inr hpairing)
    | refl point => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans first middle last ihFirst ihSecond

  · intro hconnected
    induction hconnected with
    | rel first second hstep =>
        rcases hstep with hrotation | hpairing
        · have hback : (code.reverseRotation hwell).rotation second = first := by
            change code.rotationPermutation hwell first = second at hrotation
            have h := congrArg (code.rotationPermutation hwell).symm hrotation
            have h' : first = (code.rotationPermutation hwell).symm second := by
              simpa only [Equiv.symm_apply_apply] using h
            exact h'.symm
          exact (Relation.EqvGen.rel second first
            (show (code.reverseRotation hwell).ComponentStep second first from
              Or.inl hback)).symm
        · exact Relation.EqvGen.rel first second
            (show (code.reverseRotation hwell).ComponentStep first second from
              Or.inr hpairing)
    | refl point => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans first middle last ihFirst ihSecond

theorem reverseRotation_reachableFrom_iff (code : MapCode)
    (hwell : code.WellFormed)
    (source target : Fin code.dartCount) :
    target ∈ (code.reverseRotation hwell).reachableFrom source ↔
      target ∈ code.reachableFrom source := by
  exact ((code.reverseRotation hwell).mem_reachableFrom_iff_eqvGen
      (code.reverseRotation_wellFormed hwell) source target).trans
    ((code.reverseRotation_eqvGen_iff hwell source target).trans
      (code.mem_reachableFrom_iff_eqvGen hwell source target).symm)

theorem reverseRotation_connected_iff (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).Connected ↔ code.Connected := by
  constructor
  · intro hconnected source target
    exact (code.reverseRotation_reachableFrom_iff hwell source target).mp
      (hconnected source target)
  · intro hconnected source target
    exact (code.reverseRotation_reachableFrom_iff hwell source target).mpr
      (hconnected source target)

theorem reverseRotation_vertexCount (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).vertexCount = code.vertexCount := by
  rw [(code.reverseRotation hwell).vertexCount_eq_orbitCount
      (code.reverseRotation_wellFormed hwell),
    code.vertexCount_eq_orbitCount hwell,
    code.reverseRotation_rotationPermutation hwell]
  change orbitCount ((code.rotationPermutation hwell).symm) =
    orbitCount (code.rotationPermutation hwell)
  simpa only [Equiv.Perm.inv_def] using
    (orbitCount_inv (code.rotationPermutation hwell))

theorem reverseRotation_faceCount (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).faceCount = code.faceCount := by
  rw [(code.reverseRotation hwell).faceCount_eq_orbitCount
      (code.reverseRotation_wellFormed hwell),
    code.faceCount_eq_orbitCount hwell,
    (code.reverseRotation hwell).facePermutation_eq_rotation_mul_pairing
      (code.reverseRotation_wellFormed hwell),
    code.facePermutation_eq_rotation_mul_pairing hwell,
    code.reverseRotation_rotationPermutation hwell,
    code.reverseRotation_pairingPermutation hwell]
  exact DartExpansion.reverseFace_orbitCount _ _ hwell.2.1

theorem reverseRotation_eulerCharacteristic (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).eulerCharacteristic =
      code.eulerCharacteristic := by
  unfold eulerCharacteristic
  rw [code.reverseRotation_vertexCount hwell,
    code.reverseRotation_faceCount hwell]
  rfl

theorem reverseRotation_isPlane_iff (code : MapCode)
    (hwell : code.WellFormed) :
    (code.reverseRotation hwell).IsPlane ↔ code.IsPlane := by
  constructor
  · rintro ⟨_, hnonempty, hconnected, heuler⟩
    exact ⟨hwell, hnonempty,
      (code.reverseRotation_connected_iff hwell).mp hconnected,
      (code.reverseRotation_eulerCharacteristic hwell) ▸ heuler⟩
  · rintro ⟨_, hnonempty, hconnected, heuler⟩
    exact ⟨code.reverseRotation_wellFormed hwell, hnonempty,
      (code.reverseRotation_connected_iff hwell).mpr hconnected,
      (code.reverseRotation_eulerCharacteristic hwell).symm ▸ heuler⟩
end Undec.Core.Holant.Source.MapCode
