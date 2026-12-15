module

public import Undec.Core.Holant.Problem.PottsMedialCableFaceSteps
public import Undec.Core.Holant.Source.GeneratedComponents
public import Mathlib.Tactic

/-!
# Connectivity of the medial cable

Every physical strand at one site lies on the site's single cyclic
row. Equality turns join site rows according to the connected source
map. The extra cable strands therefore add faces without adding
components.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Source.Permutation

/-- The site graph after suppressing binary equality-turn vertices. -/
noncomputable def cableSiteSystem
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    PermutationSystem (CablePort code u) where
  left := cableSiteRotation code hwell u
  right := cableTurnRotation code hwell u

/-- All local positions of one source-edge site belong to its one
site-rotation cycle. -/
theorem cableSiteSystem_connected_sameSite
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : LowerEndpoint code.pairing)
    (first second : Fin (4 * u)) :
    (cableSiteSystem code hwell u).Connected
      (siteCablePortEquiv code hwell u (representative, first))
      (siteCablePortEquiv code hwell u (representative, second)) := by
  let lower := LowerEndpoint code.pairing
  letI : Finite lower :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let e : Fin (4 * u) × lower ≃ CablePort code u :=
    (Equiv.prodComm (Fin (4 * u)) lower).trans
      (siteCablePortEquiv code hwell u)
  have hintertwines :
      ∀ point : Fin (4 * u) × lower,
        e (prodIdentity (β := lower) (finRotate (4 * u)) point) =
          cableSiteRotation code hwell u (e point) := by
    rintro ⟨port, rep⟩
    simp [e, cableSiteRotation, prodIdentity]
  have hsource :
      (prodIdentity (β := lower) (finRotate (4 * u))).SameCycle
        (first, representative) (second, representative) :=
    (prodCongr_one_sameCycle_iff _ _ _).mpr
      ⟨finRotate_sameCycle first second, rfl⟩
  have htarget :
      (cableSiteRotation code hwell u).SameCycle
        (e (first, representative))
        (e (second, representative)) :=
    (sameCycle_congr e hintertwines _ _).mp hsource
  exact (cableSiteSystem code hwell u).connected_of_left_sameCycle
    htarget

/-- Every cable port at a source dart is connected through its site
row to the own port at physical strand zero. -/
theorem cableSiteSystem_connected_own
    (code : MapCode) (hwell : code.WellFormed)
    (u : ℕ) (hu : 0 < u)
    (dart : Fin code.dartCount) (role : Bool) (strand : Fin u) :
    (cableSiteSystem code hwell u).Connected
      ((dart, role), strand) ((dart, false), ⟨0, hu⟩) := by
  letI : NeZero u := ⟨by omega⟩
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    cases role
    · simpa [siteCablePortEquiv_side0] using
        cableSiteSystem_connected_sameSite code hwell u
          representative
          (finProdFinEquiv ((0 : Fin 4), strand))
          (finProdFinEquiv ((0 : Fin 4), (0 : Fin u)))
    · simpa [siteCablePortEquiv_side1,
        siteCablePortEquiv_side0] using
        cableSiteSystem_connected_sameSite code hwell u
          representative
          (finProdFinEquiv ((1 : Fin 4), Fin.rev strand))
          (finProdFinEquiv ((0 : Fin 4), (0 : Fin u)))
  · change code.pairing representative.val = dart at hrep
    subst dart
    cases role
    · simpa [siteCablePortEquiv_side2] using
        cableSiteSystem_connected_sameSite code hwell u
          representative
          (finProdFinEquiv ((2 : Fin 4), strand))
          (finProdFinEquiv ((2 : Fin 4), (0 : Fin u)))
    · simpa [siteCablePortEquiv_side3,
        siteCablePortEquiv_side2] using
        cableSiteSystem_connected_sameSite code hwell u
          representative
          (finProdFinEquiv ((3 : Fin 4), Fin.rev strand))
          (finProdFinEquiv ((2 : Fin 4), (0 : Fin u)))

/-- The two ends of a source edge meet at one medial site. -/
theorem cableSiteSystem_connected_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (u : ℕ) (hu : 0 < u)
    (dart : Fin code.dartCount) :
    (cableSiteSystem code hwell u).Connected
      ((dart, false), ⟨0, hu⟩)
      ((code.pairing dart, false), ⟨0, hu⟩) := by
  letI : NeZero u := ⟨by omega⟩
  let endpoint := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  obtain ⟨⟨large, representative⟩, hrep⟩ :=
    endpoint.surjective dart
  cases large
  · change representative.val = dart at hrep
    subst dart
    simpa [siteCablePortEquiv_side0,
      siteCablePortEquiv_side2] using
      cableSiteSystem_connected_sameSite code hwell u
        representative
        (finProdFinEquiv ((0 : Fin 4), (0 : Fin u)))
        (finProdFinEquiv ((2 : Fin 4), (0 : Fin u)))
  · change code.pairing representative.val = dart at hrep
    subst dart
    simpa [siteCablePortEquiv_side0,
      siteCablePortEquiv_side2,
      hwell.2.1 representative.val] using
      cableSiteSystem_connected_sameSite code hwell u
        representative
        (finProdFinEquiv ((2 : Fin 4), (0 : Fin u)))
        (finProdFinEquiv ((0 : Fin 4), (0 : Fin u)))

/-- A source-rotation step lifts through the successor port and its
equality turn. -/
theorem cableSiteSystem_connected_rotation
    (code : MapCode) (hwell : code.WellFormed)
    (u : ℕ) (hu : 0 < u)
    (dart : Fin code.dartCount) :
    (cableSiteSystem code hwell u).Connected
      ((dart, false), ⟨0, hu⟩)
      ((code.rotation dart, false), ⟨0, hu⟩) := by
  let first : CablePort code u := ((dart, false), ⟨0, hu⟩)
  let middle : CablePort code u := ((dart, true), ⟨0, hu⟩)
  let last : CablePort code u :=
    ((code.rotation dart, false), ⟨0, hu⟩)
  have hsite : (cableSiteSystem code hwell u).Connected
      first middle :=
    (cableSiteSystem_connected_own code hwell u hu
      dart true ⟨0, hu⟩).symm
  have hturn : (cableSiteSystem code hwell u).Connected
      middle last := by
    apply Relation.EqvGen.rel
    right
    change cableTurnRotation code hwell u middle = last
    simpa [middle, last, MapCode.rotationPermutation_apply] using
      cableTurnRotation_next code hwell u dart ⟨0, hu⟩
  exact Relation.EqvGen.trans _ _ _ hsite hturn

/-- Every generated source path lifts to the own ports at cable
strand zero. -/
theorem cableSiteSystem_connected_own_of_source
    (code : MapCode) (hwell : code.WellFormed)
    (u : ℕ) (hu : 0 < u)
    {first second : Fin code.dartCount}
    (hconnected : Relation.EqvGen code.ComponentStep
      first second) :
    (cableSiteSystem code hwell u).Connected
      ((first, false), ⟨0, hu⟩)
      ((second, false), ⟨0, hu⟩) := by
  change Relation.EqvGen (cableSiteSystem code hwell u).Step
    ((first, false), ⟨0, hu⟩)
    ((second, false), ⟨0, hu⟩)
  apply eqvGen_map_of_rel
    (fun dart => (((dart, false), ⟨0, hu⟩) : CablePort code u))
    (fun first second hstep => ?_) hconnected
  rcases hstep with hrotation | hpairing
  · rw [← hrotation]
    exact cableSiteSystem_connected_rotation code hwell u hu first
  · rw [← hpairing]
    exact cableSiteSystem_connected_pairing code hwell u hu first

/-- A connected source plane map has one component after inserting
all physical medial cable strands. -/
theorem cableSiteSystem_connected_of_source
    (code : MapCode) (hplane : code.IsPlane)
    (u : ℕ) (hu : 0 < u)
    (first second : CablePort code u) :
    (cableSiteSystem code hplane.1 u).Connected first second := by
  rcases first with ⟨⟨firstDart, firstRole⟩, firstStrand⟩
  rcases second with ⟨⟨secondDart, secondRole⟩, secondStrand⟩
  have hsource : Relation.EqvGen code.ComponentStep
      firstDart secondDart :=
    (code.mem_reachableFrom_iff_eqvGen hplane.1
      firstDart secondDart).mp
        (hplane.2.2.1 firstDart secondDart)
  have hfirst := cableSiteSystem_connected_own code hplane.1
    u hu firstDart firstRole firstStrand
  have hmiddle := cableSiteSystem_connected_own_of_source
    code hplane.1 u hu hsource
  have hsecond := cableSiteSystem_connected_own code hplane.1
    u hu secondDart secondRole secondStrand
  exact Relation.EqvGen.trans _ _ _ hfirst
    (Relation.EqvGen.trans _ _ _ hmiddle hsecond.symm)

end Undec.Core.Holant.Problem.PottsMedial
