module

public import Undec.Core.Holant.Source.MapFiniteLeafMatchingJoin
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Connectivity of a finite matching of map leaves

A disjoint matching of rotation-fixed leaves keeps every old component
path and adds a path between the endpoints of each matched pair.
Thus a spanning certificate using old map steps and the matched pairs
proves connectivity of the joined map without a planarity hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

/-- The old component steps together with the declared leaf pairs
generate all darts. -/
def LeafPairSpanning (code : MapCode)
    (pairs : List (Fin code.dartCount × Fin code.dartCount)) : Prop :=
  ∀ first second,
    Relation.EqvGen
      (fun source target => code.ComponentStep source target ∨
        ∃ pair ∈ pairs, source = pair.1 ∧ target = pair.2)
      first second

/-- Every old component step remains a path after a matching of
rotation-fixed leaves. The endpoints of an old rotation step are
equal when its source is one of the fixed leaves. -/
theorem joinLeafPairs_oldStep_connected
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (first second : Fin code.dartCount)
    (hstep : code.ComponentStep first second) :
    Relation.EqvGen (code.joinLeafPairs pairs).ComponentStep
      first second := by
  rcases hstep with hrotation | hpairing
  · by_cases hmem : first ∈ leafPairEndpoints pairs
    · have heq : first = second := (hfixed first hmem).symm.trans hrotation
      rw [← heq]
      exact Relation.EqvGen.refl first
    · apply Relation.EqvGen.rel
      exact Or.inl ((code.joinLeafPairs_rotation_other hwell pairs first hmem).trans
        hrotation)
  · apply Relation.EqvGen.rel
    exact Or.inr ((code.joinLeafPairs_pairing pairs first).trans hpairing)

/-- Every declared pair becomes a component path in the joined map. -/
theorem joinLeafPairs_pair_connected
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (pair : Fin code.dartCount × Fin code.dartCount)
    (hmem : pair ∈ pairs) :
    Relation.EqvGen (code.joinLeafPairs pairs).ComponentStep
      pair.1 pair.2 := by
  apply Relation.EqvGen.rel
  exact Or.inl (code.joinLeafPairs_rotation_pair hwell pairs
    hdisjoint hfixed pair hmem).1

/-- A spanning certificate on the base components and paired leaves
proves connectivity of the final joined map. -/
theorem joinLeafPairs_connected_of_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (hspan : code.LeafPairSpanning pairs) :
    (code.joinLeafPairs pairs).Connected := by
  let joined := code.joinLeafPairs pairs
  have hjoined : joined.WellFormed := code.joinLeafPairs_wellFormed hwell pairs
  intro first second
  apply (joined.mem_reachableFrom_iff_eqvGen hjoined first second).2
  apply eqvGen_map_of_rel id
    (sourceRelation := fun source target =>
      code.ComponentStep source target ∨
        ∃ pair ∈ pairs, source = pair.1 ∧ target = pair.2)
  · intro source target hstep
    rcases hstep with hold | ⟨pair, hmem, hsource, htarget⟩
    · exact code.joinLeafPairs_oldStep_connected hwell pairs hfixed
        source target hold
    · subst source
      subst target
      exact code.joinLeafPairs_pair_connected hwell pairs
        hdisjoint hfixed pair hmem
  · exact hspan first second

end Undec.Core.Holant.Source.MapCode
