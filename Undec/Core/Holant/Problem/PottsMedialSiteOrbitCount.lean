module

public import Undec.Core.Holant.Problem.PottsMedialSitePermutation
public import Undec.Core.Holant.Source.FinitePairing
public import Undec.Core.Holant.Source.OrbitCountRotation
public import Undec.Core.Holant.Source.PermutationOrbitProductIdentity
public import Mathlib.Tactic

/-!
# One medial site orbit per source edge

The local four-port site rotation is a single quarter-turn on the
four Boolean port states above each source edge representative.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Source.Permutation

/-- The four port positions of a site, with the first Boolean choosing
the paired source dart and the second choosing own or successor. -/
def quarterTurn : Equiv.Perm (Bool × Bool) :=
  siteRotation (Equiv.swap false true)
    (fun side => by cases side <;> decide)

/-- The numeric `Fin 4` port order is
`(r,own), (r,next), (αr,own), (αr,next)`. -/
def quarterTurnPortEquiv : Fin 4 ≃ Bool × Bool :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr finTwoEquiv finTwoEquiv)

theorem quarterTurnPortEquiv_intertwines (port : Fin 4) :
    quarterTurnPortEquiv (finRotate 4 port) =
      quarterTurn (quarterTurnPortEquiv port) := by
  fin_cases port <;>
    decide

theorem quarterTurn_orbitCount : orbitCount quarterTurn = 1 := by
  have h := orbitCount_conj_equiv quarterTurnPortEquiv
    quarterTurnPortEquiv_intertwines
  rw [orbitCount_finRotate] at h
  simpa using h.symm

/-- Relabel the four Boolean site positions at each canonical source
edge representative as one source dart together with its port role. -/
noncomputable def sitePortEquiv
    (code : MapCode) (hwell : code.WellFormed) :
    (Bool × Bool) × LowerEndpoint code.pairing ≃
      (Fin code.dartCount × Bool) := by
  let lower := LowerEndpoint code.pairing
  let e0 := boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2
  exact {
    toFun := fun position =>
      (e0 (position.1.1, position.2), position.1.2)
    invFun := fun position =>
      (((e0.symm position.1).1, position.2),
        (e0.symm position.1).2)
    left_inv := by
      rintro ⟨⟨large, role⟩, representative⟩
      simp [e0]
    right_inv := by
      rintro ⟨dart, role⟩
      simp [e0] }

/-- The source edge's two darts and two roles form one 4-cycle of the
site rotation. -/
theorem sitePortEquiv_intertwines
    (code : MapCode) (hwell : code.WellFormed)
    (position : (Bool × Bool) × LowerEndpoint code.pairing) :
    sitePortEquiv code hwell
        ((prodIdentity (β := LowerEndpoint code.pairing)
          quarterTurn) position) =
      siteRotation (code.pairingPermutation hwell)
        hwell.2.1 (sitePortEquiv code hwell position) := by
  rcases position with ⟨⟨large, role⟩, representative⟩
  cases large <;> cases role <;>
    simp [sitePortEquiv, prodIdentity,
      quarterTurn, siteRotation,
      boolProdLowerEndpointEquiv,
      MapCode.pairingPermutation_apply,
      hwell.2.1 representative.val]

/-- The site rotation has one orbit per undirected source edge. -/
theorem siteRotation_orbitCount_eq_edgeCount
    (code : MapCode) (hwell : code.WellFormed) :
    orbitCount (siteRotation
      (code.pairingPermutation hwell) hwell.2.1) =
        code.edgeCount := by
  classical
  let lower := LowerEndpoint code.pairing
  letI : Finite lower :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype lower := Fintype.ofFinite _
  have htransport := orbitCount_conj_equiv
    (sitePortEquiv code hwell)
    (sitePortEquiv_intertwines code hwell)
  rw [orbitCount_prodCongr_one, quarterTurn_orbitCount] at htransport
  have hcard : Fintype.card lower = code.edgeCount := by
    rw [← planarPottsEdgeRepresentatives_card_eq_edgeCount code hwell]
    simp [lower, LowerEndpoint, planarPottsEdgeRepresentatives,
      Fintype.card_subtype]
  rw [hcard] at htransport
  simpa using htransport.symm

end Undec.Core.Holant.Problem.PottsMedial
