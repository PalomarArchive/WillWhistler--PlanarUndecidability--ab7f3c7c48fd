module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSwitchPrefix

/-!
# Every prefix successor step is a physical blue edge

The finite graph after the first `t` special split edits contains
every edge of the corresponding target-swapped successor. The proof
uses exact north/south endpoint persistence at selected special
halves and shows that a witness for any other successor step cannot
be one of the edited occurrences.

This direction suffices to prove connectedness when the successor
has one orbit. Reverse edge coverage and numbered `MapCode`
identification are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- A fixed edge witnessing an old successor step avoids both edited
occurrences at any special index where the predecessor is different. -/
theorem radialTileOldStep_edge_avoids
    (k j : ℕ) (hj : j + 1 < k)
    (slot : RadialTileSlot k)
    (hright : slot ≠ radialTileSpecialRightSlot k j hj)
    (hleft : slot ≠ radialTileSpecialLeftSlot k j hj)
    (edge : RadialSquareBlueEdge k)
    (hstep :
      (radialTileSlotHalf slot = edge.sourceHalf ∧
        radialTileSlotHalf
            (radialTileSlotNextPerm k (by omega) slot) = edge.targetHalf) ∨
      (radialTileSlotHalf slot = edge.targetHalf ∧
        radialTileSlotHalf
            (radialTileSlotNextPerm k (by omega) slot) = edge.sourceHalf)) :
    edge ≠ radialBandSpecialSouthEdge k j hj ∧
      edge ≠ radialBandSpecialNorthEdge k j hj := by
  constructor
  · intro heq
    subst edge
    apply no_back_avoids_pair radialTileSlotHalf
      (radialTileSlotHalf_bijective k (by omega)).1
      (radialTileSlotNextPerm k (by omega)) slot
      (radialTileSpecialRightSlot k j hj)
      (radialTileSpecialRightTarget k (by omega) j)
      hright (radialTileSpecialRightTarget_not_back k j hj)
      _ _
    · right
      exact ⟨(radialTileSpecialRightTarget_half k j hj).symm,
        (radialBandSpecialSouth_target k j hj).trans
          (radialTileSpecialRight_half k j hj).symm⟩
    · exact hstep
  · intro heq
    subst edge
    apply no_back_avoids_pair radialTileSlotHalf
      (radialTileSlotHalf_bijective k (by omega)).1
      (radialTileSlotNextPerm k (by omega)) slot
      (radialTileSpecialLeftSlot k j hj)
      (radialTileSpecialLeftTarget k (by omega) j)
      hleft (radialTileSpecialLeftTarget_not_back k j hj)
      _ _
    · left
      exact ⟨(radialBandSpecialNorth_source k j hj).trans
          (radialTileSpecialLeft_half k j hj).symm,
        (radialTileSpecialLeftTarget_half k j hj).symm⟩
    · exact hstep

/-- Undirected adjacency in the typed graph after the first `t`
special split edits. -/
def radialSquareBluePrefixAdjacent
    (k t : ℕ) (first second : RadialSquareHalf k) : Prop :=
  ∃ edge : RadialSquareBlueEdge k,
    (first = (radialSquareBluePrefixGraph k t).source edge ∧
      second = (radialSquareBluePrefixGraph k t).target edge) ∨
    (first = (radialSquareBluePrefixGraph k t).target edge ∧
      second = (radialSquareBluePrefixGraph k t).source edge)

/-- Every step of the prefix successor is realized by an edge
occurrence of the simultaneously edited typed graph. -/
theorem radialTileSwitchPrefix_blue_adjacent
    (k : ℕ) (hk : 0 < k) (t : ℕ) (ht : t < k)
    (slot : RadialTileSlot k) :
    radialSquareBluePrefixAdjacent k t
      (radialTileSlotHalf slot)
      (radialTileSlotHalf
        (radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
          (radialTileSpecialRightTarget k hk)
          (radialTileSpecialLeftTarget k hk) t slot)) := by
  classical
  by_cases hright : ∃ i : ℕ, ∃ hi : i < t,
      ∃ hvalid : i + 1 < k,
        slot = radialTileSpecialRightSlot k i hvalid
  · obtain ⟨i, hi, hvalid, rfl⟩ := hright
    rw [radialTileSwitchPrefix_right k hk t i ht hi hvalid]
    refine ⟨radialBandSpecialNorthEdge k i hvalid, Or.inl ?_⟩
    constructor
    · rw [radialSquareBluePrefixGraph_north_source k t i ht hi hvalid]
      exact (radialTileSpecialRight_half k i hvalid).symm
    · rw [radialSquareBluePrefixGraph_north_target k t i ht hvalid]
      exact radialTileSpecialLeftTarget_half k i hvalid
  by_cases hleft : ∃ i : ℕ, ∃ hi : i < t,
      ∃ hvalid : i + 1 < k,
        slot = radialTileSpecialLeftSlot k i hvalid
  · obtain ⟨i, hi, hvalid, rfl⟩ := hleft
    rw [radialTileSwitchPrefix_left k hk t i ht hi hvalid]
    refine ⟨radialBandSpecialSouthEdge k i hvalid, Or.inr ?_⟩
    constructor
    · rw [radialSquareBluePrefixGraph_south_target k t i ht hi hvalid]
      exact (radialTileSpecialLeft_half k i hvalid).symm
    · rw [radialSquareBluePrefixGraph_south_source k t i ht hvalid]
      exact radialTileSpecialRightTarget_half k i hvalid
  have hother (j : ℕ) (hj : j < t) (hvalid : j + 1 < k) :
      slot ≠ radialTileSpecialRightSlot k j hvalid ∧
      slot ≠ radialTileSpecialLeftSlot k j hvalid := by
    constructor
    · intro heq
      exact hright ⟨j, hj, hvalid, heq⟩
    · intro heq
      exact hleft ⟨j, hj, hvalid, heq⟩
  rw [radialTilePrefix_avoids_initial k hk t ht slot hother]
  have hadj := radialTileSlotNext_blue_adjacent k hk slot
  change (∃ edge, _ ∧ _) ∨ (∃ edge, _ ∧ _) at hadj
  rcases hadj with ⟨edge, hsource, htarget⟩ |
    ⟨edge, htarget, hsource⟩
  · have havoid (j : ℕ) (hj : j < t) (hvalid : j + 1 < k) :=
      radialTileOldStep_edge_avoids k j hvalid slot
        (hother j hj hvalid).1 (hother j hj hvalid).2
        edge (Or.inl ⟨hsource, htarget⟩)
    refine ⟨edge, Or.inl ?_⟩
    constructor
    · rw [radialSquareBluePrefixGraph_source_other k t ht edge
        (by intro j hj hvalid; exact (havoid j hj hvalid).2)]
      exact hsource
    · rw [radialSquareBluePrefixGraph_target_other k t ht edge
        (by intro j hj hvalid; exact (havoid j hj hvalid).1)]
      exact htarget
  · have havoid (j : ℕ) (hj : j < t) (hvalid : j + 1 < k) :=
      radialTileOldStep_edge_avoids k j hvalid slot
        (hother j hj hvalid).1 (hother j hj hvalid).2
        edge (Or.inr ⟨hsource, htarget⟩)
    refine ⟨edge, Or.inr ?_⟩
    constructor
    · rw [radialSquareBluePrefixGraph_target_other k t ht edge
        (by intro j hj hvalid; exact (havoid j hj hvalid).1)]
      exact hsource
    · rw [radialSquareBluePrefixGraph_source_other k t ht edge
        (by intro j hj hvalid; exact (havoid j hj hvalid).2)]
      exact htarget

end Undec.Core.Holant.Problem
