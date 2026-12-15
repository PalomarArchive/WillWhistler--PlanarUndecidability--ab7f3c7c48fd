module

public import Undec.Core.Holant.Problem.PottsMedialCableRotation
public import Mathlib.Tactic

/-!
# Face steps of the reversed medial cable

These arithmetic lemmas connect the four-block numeric row order to
the boundary and internal-lens face permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing

private theorem finRotate_fourBlock_inside
    (n : ℕ) (side : Fin 4) (gap : Fin n) :
    finRotate (4 * (n + 1))
        (finProdFinEquiv (side, gap.castSucc)) =
      finProdFinEquiv (side, gap.succ) := by
  have hprod : (n + 1) * side.val ≤ (n + 1) * 3 :=
    Nat.mul_le_mul_left _ (by omega)
  have hlt : gap.val + (n + 1) * side.val + 1 <
      4 * (n + 1) := by omega
  apply Fin.ext
  simp [finRotate_apply, finProdFinEquiv, Fin.val_add,
    Nat.mod_eq_of_lt hlt]
  omega

private theorem finRotate_fourBlock_boundary
    (n : ℕ) (side : Fin 4) :
    finRotate (4 * (n + 1))
        (finProdFinEquiv (side, Fin.last n)) =
      finProdFinEquiv (finRotate 4 side, 0) := by
  fin_cases side
  all_goals
    apply Fin.ext
    simp [finRotate_apply, finProdFinEquiv, Fin.val_add,
      Fin.last]
    first
    | exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    | rw [show n + (n + 1) * 3 + 1 =
          4 * (n + 1) by omega, Nat.mod_self]

/-- A local site-port slot before the global numeric edge label. -/
noncomputable def localCableSitePort
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (representative : LowerEndpoint code.pairing)
    (side : Fin 4) (strand : Fin (n + 1)) :
    CablePort code (n + 1) :=
  siteCablePortEquiv code hwell (n + 1)
    (representative, finProdFinEquiv (side, strand))

/-- Within one block, site rotation advances one local port slot. -/
theorem cableSiteRotation_local_inside
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (representative : LowerEndpoint code.pairing)
    (side : Fin 4) (gap : Fin n) :
    cableSiteRotation code hwell (n + 1)
        (localCableSitePort code hwell n representative side gap.castSucc) =
      localCableSitePort code hwell n representative side gap.succ := by
  calc
    _ = siteCablePortEquiv code hwell (n + 1)
          (representative,
            finRotate (4 * (n + 1))
              (finProdFinEquiv (side, gap.castSucc))) := by
        simp [cableSiteRotation, localCableSitePort]
    _ = _ := by rw [finRotate_fourBlock_inside]; rfl

/-- At the end of a block, site rotation enters the next cyclic
block at its first port. -/
theorem cableSiteRotation_local_boundary
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (representative : LowerEndpoint code.pairing)
    (side : Fin 4) :
    cableSiteRotation code hwell (n + 1)
        (localCableSitePort code hwell n representative side (Fin.last n)) =
      localCableSitePort code hwell n representative (finRotate 4 side) 0 := by
  calc
    _ = siteCablePortEquiv code hwell (n + 1)
          (representative,
            finRotate (4 * (n + 1))
              (finProdFinEquiv (side, Fin.last n))) := by
        simp [cableSiteRotation, localCableSitePort]
    _ = _ := by rw [finRotate_fourBlock_boundary]; rfl

/-- Away from the final strand, the physical own block advances in
strand order at either endpoint of its source edge. -/
theorem cableSiteRotation_own_inside
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (dart : Fin code.dartCount) (gap : Fin n) :
    cableSiteRotation code hwell (n + 1)
        ((dart, false), gap.castSucc) =
      ((dart, false), gap.succ) := by
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    simpa [localCableSitePort,
      siteCablePortEquiv_side0] using
      cableSiteRotation_local_inside code hwell n
        representative (0 : Fin 4) gap
  · change code.pairing representative.val = dart at hrep
    subst dart
    simpa [localCableSitePort,
      siteCablePortEquiv_side2] using
      cableSiteRotation_local_inside code hwell n
        representative (2 : Fin 4) gap

/-- At the end of an own block, the site rotation reaches its
successor block at the same physical final strand. -/
theorem cableSiteRotation_own_last
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (dart : Fin code.dartCount) :
    cableSiteRotation code hwell (n + 1)
        ((dart, false), Fin.last n) =
      ((dart, true), Fin.last n) := by
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    have hside : finRotate 4 (0 : Fin 4) = (1 : Fin 4) := by decide
    have hlocal := cableSiteRotation_local_boundary
      code hwell n representative (0 : Fin 4)
    rw [hside] at hlocal
    simpa [localCableSitePort, siteCablePortEquiv_side0,
      siteCablePortEquiv_side1] using hlocal
  · change code.pairing representative.val = dart at hrep
    subst dart
    have hside : finRotate 4 (2 : Fin 4) = (3 : Fin 4) := by decide
    have hlocal := cableSiteRotation_local_boundary
      code hwell n representative (2 : Fin 4)
    rw [hside] at hlocal
    simpa [localCableSitePort, siteCablePortEquiv_side2,
      siteCablePortEquiv_side3] using hlocal

/-- The physical successor blocks run in reverse strand order. -/
theorem cableSiteRotation_next_inside
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (dart : Fin code.dartCount) (gap : Fin n) :
    cableSiteRotation code hwell (n + 1)
        ((dart, true), Fin.rev gap.castSucc) =
      ((dart, true), Fin.rev gap.succ) := by
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    simpa [localCableSitePort,
      siteCablePortEquiv_side1] using
      cableSiteRotation_local_inside code hwell n
        representative (1 : Fin 4) gap
  · change code.pairing representative.val = dart at hrep
    subst dart
    simpa [localCableSitePort,
      siteCablePortEquiv_side3] using
      cableSiteRotation_local_inside code hwell n
        representative (3 : Fin 4) gap

/-- At physical strand zero, a successor block enters the own
block at the other endpoint of the source edge. -/
theorem cableSiteRotation_next_zero
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ)
    (dart : Fin code.dartCount) :
    cableSiteRotation code hwell (n + 1)
        ((dart, true), 0) =
      ((code.pairing dart, false), 0) := by
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    have hside : finRotate 4 (1 : Fin 4) = (2 : Fin 4) := by decide
    have hlocal := cableSiteRotation_local_boundary
      code hwell n representative (1 : Fin 4)
    rw [hside] at hlocal
    simpa [localCableSitePort, siteCablePortEquiv_side1,
      siteCablePortEquiv_side2] using hlocal
  · change code.pairing representative.val = dart at hrep
    subst dart
    have hside : finRotate 4 (3 : Fin 4) = (0 : Fin 4) := by decide
    have hlocal := cableSiteRotation_local_boundary
      code hwell n representative (3 : Fin 4)
    rw [hside] at hlocal
    simpa [localCableSitePort, siteCablePortEquiv_side3,
      siteCablePortEquiv_side0, hwell.2.1 representative.val] using hlocal

/-- Each own port is paired through its equality turn with the
successor port at the preceding source dart. -/
theorem cableTurnRotation_own
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (dart : Fin code.dartCount) (strand : Fin u) :
    cableTurnRotation code hwell u ((dart, false), strand) =
      (((code.rotationPermutation hwell).symm dart, true), strand) := by
  simp [cableTurnRotation, turnCablePortEquiv]

/-- The other half of each equality turn returns to the source
rotation successor. -/
theorem cableTurnRotation_next
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (dart : Fin code.dartCount) (strand : Fin u) :
    cableTurnRotation code hwell u ((dart, true), strand) =
      (((code.rotationPermutation hwell) dart, false), strand) := by
  simp [cableTurnRotation, turnCablePortEquiv]

/-- The boundary and lens permutation is exactly the face
permutation of the physically ordered site rows and equality turns. -/
theorem cableFaceRotation_eq_site_turn
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ) :
    cableFaceRotation code hwell n =
      cableSiteRotation code hwell (n + 1) *
        cableTurnRotation code hwell (n + 1) := by
  apply Equiv.ext
  intro port
  obtain ⟨piece, rfl⟩ :=
    (cableFacePieceEquiv code hwell n).surjective port
  rcases piece with (dart | dart) | ⟨⟨dart, gap⟩, role⟩
  · simp [cableFaceRotation, cableFacePieceRotation,
      cableFacePieceEquiv, Equiv.Perm.mul_apply,
      cableTurnRotation_own, cableSiteRotation_next_zero,
      MapCode.pairingPermutation_apply]
  · simp [cableFaceRotation, cableFacePieceRotation,
      cableFacePieceEquiv, Equiv.Perm.mul_apply,
      cableTurnRotation_next, cableSiteRotation_own_last]
  · cases role
    · have hnext := cableSiteRotation_next_inside
        code hwell n
          ((code.rotationPermutation hwell).symm dart)
          (Fin.rev gap)
      simp only [Fin.rev_castSucc, Fin.rev_succ,
        Fin.rev_rev] at hnext
      simpa [cableFaceRotation, cableFacePieceRotation,
        cableFacePieceEquiv, Equiv.Perm.mul_apply,
        cableTurnRotation_own] using hnext.symm
    · simp [cableFaceRotation, cableFacePieceRotation,
        cableFacePieceEquiv, Equiv.Perm.mul_apply,
        cableTurnRotation_next, cableSiteRotation_own_inside]
      simpa only [MapCode.rotationPermutation_apply] using
        (code.rotationPermutation hwell).apply_symm_apply dart

end Undec.Core.Holant.Problem.PottsMedial
