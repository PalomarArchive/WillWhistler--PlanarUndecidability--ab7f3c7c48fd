module

public import Undec.Core.Holant.Problem.PottsMedialCableFaces
public import Undec.Core.Holant.Source.OrbitCountRotation
public import Mathlib.Tactic

/-!
# Local rotations of the physical medial cable

The site rotation follows the four reversed-successor blocks in the
numeric schedule. The equality-turn rotation exchanges the two ends
of each source-dart cable strand. These cycle counts are the vertex
counts of the bipartite medial code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Source.Permutation

/-- Site rotation transported from the exact local `Fin (4*u)` row
order of the numeric writer. -/
noncomputable def cableSiteRotation
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Equiv.Perm (CablePort code u) :=
  ((siteCablePortEquiv code hwell u).symm.trans
      ((Equiv.refl (LowerEndpoint code.pairing)).prodCongr
        (finRotate (4 * u)))).trans
    (siteCablePortEquiv code hwell u)

/-- Equality-turn rotation transported from the exact binary rows. -/
noncomputable def cableTurnRotation
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Equiv.Perm (CablePort code u) :=
  ((turnCablePortEquiv code hwell u).symm.trans
      ((Equiv.refl (Fin code.dartCount × Fin u)).prodCongr
        (Equiv.swap false true))).trans
    (turnCablePortEquiv code hwell u)

/-- At positive width there is one site-rotation cycle per source
edge, independently of loops or parallel edges. -/
theorem cableSiteRotation_orbitCount
    (code : MapCode) (hwell : code.WellFormed)
    (u : ℕ) (hu : 0 < u) :
    orbitCount (cableSiteRotation code hwell u) =
      code.edgeCount := by
  classical
  let lower := LowerEndpoint code.pairing
  letI : Finite lower :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype lower := Fintype.ofFinite lower
  let portEquiv : Fin (4 * u) × lower ≃ CablePort code u :=
    (Equiv.prodComm (Fin (4 * u)) lower).trans
      (siteCablePortEquiv code hwell u)
  have htransport := orbitCount_conj_equiv portEquiv
    (by
      rintro ⟨port, representative⟩
      simp [portEquiv, cableSiteRotation, prodIdentity] :
      ∀ position : Fin (4 * u) × lower,
        portEquiv (prodIdentity (β := lower)
          (finRotate (4 * u)) position) =
        cableSiteRotation code hwell u
          (portEquiv position))
  rw [orbitCount_prodCongr_one, orbitCount_finRotate] at htransport
  have hnonzero : 4 * u ≠ 0 := by omega
  simp only [ite_eq_right hnonzero, one_mul] at htransport
  have hcard : Fintype.card lower = code.edgeCount := by
    rw [← planarPottsEdgeRepresentatives_card_eq_edgeCount code hwell]
    simp [lower, LowerEndpoint, planarPottsEdgeRepresentatives,
      Fintype.card_subtype]
  simpa [hcard] using htransport.symm

/-- One binary turn cycle is present for every source dart and every
cable strand. -/
theorem cableTurnRotation_orbitCount
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    orbitCount (cableTurnRotation code hwell u) =
      code.dartCount * u := by
  let turnEquiv : Bool × (Fin code.dartCount × Fin u) ≃
      CablePort code u :=
    (Equiv.prodComm Bool (Fin code.dartCount × Fin u)).trans
      (turnCablePortEquiv code hwell u)
  have htransport := orbitCount_conj_equiv turnEquiv
    (by
      rintro ⟨role, ⟨dart, strand⟩⟩
      simp [turnEquiv, cableTurnRotation, prodIdentity] :
      ∀ position : Bool × (Fin code.dartCount × Fin u),
        turnEquiv
          (prodIdentity (β := Fin code.dartCount × Fin u)
            (Equiv.swap false true) position) =
        cableTurnRotation code hwell u (turnEquiv position))
  rw [orbitCount_prodCongr_one] at htransport
  have hflip : orbitCount (Equiv.swap false true) = 1 := by
    have h := orbitCount_conj_equiv finTwoEquiv
      (by
        intro port
        fin_cases port <;> decide :
        ∀ port : Fin 2,
          finTwoEquiv (finRotate 2 port) =
            (Equiv.swap false true) (finTwoEquiv port))
    rw [orbitCount_finRotate] at h
    simpa using h.symm
  rw [hflip] at htransport
  simpa using htransport.symm

end Undec.Core.Holant.Problem.PottsMedial
