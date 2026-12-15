module

public import Undec.Core.Holant.Problem.PlanarPottsPolynomial
public import Undec.Core.Holant.Source.FinitePairing

/-!
# Number of smaller-dart edge representatives

The fixed-point-free involution partitions the public dart carrier into
two-element edges. Exactly one dart of each edge is numerically smaller.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
    (code : MapCode) (hwell : code.WellFormed) :
    2 * (planarPottsEdgeRepresentatives code).card =
      code.dartCount := by
  classical
  let lower := FinitePairing.LowerEndpoint code.pairing
  letI : Finite lower :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype lower := Fintype.ofFinite _
  have hfilter :
      (planarPottsEdgeRepresentatives code).card =
        Fintype.card lower := by
    simp [planarPottsEdgeRepresentatives, lower,
      FinitePairing.LowerEndpoint, Fintype.card_subtype]
  have hdouble : 2 * Fintype.card lower = code.dartCount := by
    have hcard := Fintype.card_congr
      (FinitePairing.boolProdLowerEndpointEquiv code.pairing
        hwell.2.1 hwell.2.2)
    simpa [Fintype.card_prod, lower] using hcard
  rw [hfilter]
  exact hdouble

theorem planarPottsEdgeRepresentatives_card_eq_edgeCount
    (code : MapCode) (hwell : code.WellFormed) :
    (planarPottsEdgeRepresentatives code).card = code.edgeCount := by
  have hdouble :=
    planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount code hwell
  simp only [MapCode.edgeCount]
  omega

theorem MapCode.dartCount_eq_two_mul_edgeCount
    (code : MapCode) (hwell : code.WellFormed) :
    code.dartCount = 2 * code.edgeCount := by
  rw [← planarPottsEdgeRepresentatives_card_eq_edgeCount code hwell]
  exact (planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
    code hwell).symm

end Undec.Core.Holant.Problem
