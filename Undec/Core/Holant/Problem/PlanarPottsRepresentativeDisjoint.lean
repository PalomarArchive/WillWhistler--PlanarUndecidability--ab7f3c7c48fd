module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesGroupBridge
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex

/-!
# Distinct original Potts edge representatives are pairing-disjoint

The all-edge writer visits each smaller-dart representative exactly
once. The partner of such a representative is the larger dart, and is
therefore never another representative. These elementary facts supply
the non-interference hypotheses for the grouped writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem planarPottsRepresentative_lt_partner
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount)
    (hmem : dart ∈ planarPottsEdgeRepresentatives input.val) :
    dart < input.val.pairing dart := by
  simpa only [planarPottsEdgeRepresentatives,
    Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- The larger dart of an edge is never a representative of another
edge. This covers loops and parallel edges, which are distinguished
by dart occurrences. -/
theorem planarPottsRepresentative_ne_partner
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hfirst : first ∈ planarPottsEdgeRepresentatives input.val)
    (hsecond : second ∈ planarPottsEdgeRepresentatives input.val) :
    first ≠ input.val.pairing second := by
  intro heq
  have hltFirst := planarPottsRepresentative_lt_partner
    input first hfirst
  have hltSecond := planarPottsRepresentative_lt_partner
    input second hsecond
  have hpair := input.property.1.2.1 second
  rw [heq, hpair] at hltFirst
  omega

/-- Distinct representative edges have different larger darts as well. -/
theorem planarPottsPartners_ne_of_representatives_ne
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hne : first ≠ second) :
    input.val.pairing first ≠ input.val.pairing second := by
  intro heq
  have h := congrArg input.val.pairing heq
  rw [input.property.1.2.1 first,
    input.property.1.2.1 second] at h
  exact hne h

/-- The computable sorted list of original edge representatives is
pairwise distinct. -/
theorem planarPottsSortedRepresentatives_nodup
    (input : PlanarPottsInput) :
    (planarPottsSortedEdgeRepresentatives input.val).Nodup :=
  Finset.sort_nodup
    (planarPottsEdgeRepresentatives input.val) (· ≤ ·)

end Undec.Core.Holant.Problem
