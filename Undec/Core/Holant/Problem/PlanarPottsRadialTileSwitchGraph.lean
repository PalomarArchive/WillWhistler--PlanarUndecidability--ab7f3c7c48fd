module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSwitchOrbit

/-!
# One special switch at every blue successor step

The two edited edge occurrences realize the two changed successor
steps. Every other successor step has an edge witness different from
those two occurrences, so it survives the physical edit. This gives
a full one-switch edge-by-edge comparison for the typed finite graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Every old whole-tile successor step follows a physical blue edge. -/
theorem radialTileSlotNext_blue_adjacent
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialSquareBlueAdjacent k
      (radialTileSlotHalf slot)
      (radialTileSlotHalf (radialTileSlotNextPerm k hk slot)) := by
  simpa [radialTileSlotHalf, radialTileSlotNextPerm_apply] using
    (radialBandSlotNext_blue_adjacent k slot.1.val slot.1.isLt slot.2)

/-- The successor does not traverse the special south edge a second
time in the opposite direction. -/
theorem radialTileSpecialRightTarget_not_back
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotNextPerm k (by omega)
        (radialTileSpecialRightTarget k (by omega) j) ≠
      radialTileSpecialRightSlot k j hj := by
  intro heq
  have hpos := congrArg
    (fun slot : RadialTileSlot k => slot.2.2.val) heq
  simp [radialTileSlotNextPerm_apply,
    radialTileSpecialRightTarget,
    radialTileSpecialRightSlot, hj,
    radialBandSlotNext, show k - 1 ≠ 0 by omega] at hpos
  omega

/-- The successor does not traverse the special north edge a second
time in the opposite direction. -/
theorem radialTileSpecialLeftTarget_not_back
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotNextPerm k (by omega)
        (radialTileSpecialLeftTarget k (by omega) j) ≠
      radialTileSpecialLeftSlot k j hj := by
  intro heq
  have hrow := congrArg
    (fun slot : RadialTileSlot k => slot.2.1.val) heq
  simp [radialTileSlotNextPerm_apply,
    radialTileSpecialLeftTarget,
    radialTileSpecialLeftSlot, hj,
    radialBandSlotNext] at hrow

theorem no_back_avoids_pair
    {α β : Type*} (encode : α → β) (hinj : Function.Injective encode)
    (next : α → α) (slot first second : α)
    (hfirst : slot ≠ first)
    (hback : next second ≠ first)
    (source target : β)
    (hends :
      (source = encode first ∧ target = encode second) ∨
      (source = encode second ∧ target = encode first))
    (hstep :
      (encode slot = source ∧ encode (next slot) = target) ∨
      (encode slot = target ∧ encode (next slot) = source)) :
    False := by
  rcases hends with ⟨hsource, htarget⟩ | ⟨hsource, htarget⟩
  · rcases hstep with ⟨hslot, _⟩ | ⟨hslot, hnext⟩
    · exact hfirst (hinj (hslot.trans hsource))
    · have hs : slot = second := hinj (hslot.trans htarget)
      subst slot
      exact hback (hinj (hnext.trans hsource))
  · rcases hstep with ⟨hslot, hnext⟩ | ⟨hslot, _⟩
    · have hs : slot = second := hinj (hslot.trans hsource)
      subst slot
      exact hback (hinj (hnext.trans htarget))
    · exact hfirst (hinj (hslot.trans htarget))

/-- If a successor predecessor is neither changed special half,
any edge witnessing its old step is untouched by the physical edit. -/
theorem radialTileOldStep_witness_other
    (k j : ℕ) (hj : j + 1 < k)
    (slot : RadialTileSlot k)
    (hright : slot ≠ radialTileSpecialRightSlot k j hj)
    (hleft : slot ≠ radialTileSpecialLeftSlot k j hj) :
    ∃ edge : RadialSquareBlueEdge k,
      edge ≠ radialBandSpecialSouthEdge k j hj ∧
      edge ≠ radialBandSpecialNorthEdge k j hj ∧
      ((radialTileSlotHalf slot = edge.sourceHalf ∧
          radialTileSlotHalf (radialTileSlotNextPerm k (by omega) slot) =
            edge.targetHalf) ∨
       (radialTileSlotHalf slot = edge.targetHalf ∧
          radialTileSlotHalf (radialTileSlotNextPerm k (by omega) slot) =
            edge.sourceHalf)) := by
  have hadj := radialTileSlotNext_blue_adjacent k (by omega) slot
  change (∃ edge, _ ∧ _) ∨ (∃ edge, _ ∧ _) at hadj
  rcases hadj with ⟨edge, hsource, htarget⟩ |
    ⟨edge, htarget, hsource⟩
  · refine ⟨edge, ?_, ?_, Or.inl ⟨hsource, htarget⟩⟩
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
        exact ⟨radialTileSpecialRightTarget_half k j hj |>.symm,
          (radialBandSpecialSouth_target k j hj).trans
            (radialTileSpecialRight_half k j hj).symm⟩
      · exact Or.inl ⟨hsource, htarget⟩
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
      · exact Or.inl ⟨hsource, htarget⟩
  · refine ⟨edge, ?_, ?_, Or.inr ⟨hsource, htarget⟩⟩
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
      · exact Or.inr ⟨hsource, htarget⟩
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
      · exact Or.inr ⟨hsource, htarget⟩

/-- Undirected adjacency in the graph with one physically changed
special split. -/
def radialSquareBlueSwitchAdjacent
    (k j : ℕ) (hj : j + 1 < k)
    (first second : RadialSquareHalf k) : Prop :=
  ∃ edge : RadialSquareBlueEdge k,
    (first = (radialSquareBlueSwitchAt k j hj).source edge ∧
      second = (radialSquareBlueSwitchAt k j hj).target edge) ∨
    (first = (radialSquareBlueSwitchAt k j hj).target edge ∧
      second = (radialSquareBlueSwitchAt k j hj).source edge)

/-- Every successor step of the one-target-swap permutation is
realized by a physical edge occurrence after the special split edit. -/
theorem radialTileSingleSwitchedPerm_blue_adjacent
    (k j : ℕ) (hj : j + 1 < k)
    (slot : RadialTileSlot k) :
    radialSquareBlueSwitchAdjacent k j hj
      (radialTileSlotHalf slot)
      (radialTileSlotHalf
        (radialTileSingleSwitchedPerm k j hj slot)) := by
  by_cases hright : slot = radialTileSpecialRightSlot k j hj
  · subst slot
    obtain ⟨hsource, htarget⟩ :=
      radialTileSwitched_right_north_edge k j hj
    exact ⟨radialBandSpecialNorthEdge k j hj,
      Or.inl ⟨hsource.symm, htarget.symm⟩⟩
  by_cases hleft : slot = radialTileSpecialLeftSlot k j hj
  · subst slot
    obtain ⟨htarget, hsource⟩ :=
      radialTileSwitched_left_south_edge k j hj
    exact ⟨radialBandSpecialSouthEdge k j hj,
      Or.inr ⟨htarget.symm, hsource.symm⟩⟩
  obtain ⟨edge, hsouth, hnorth, hstep⟩ :=
    radialTileOldStep_witness_other k j hj slot hright hleft
  rw [radialTileSingleSwitchedPerm_other k j hj slot hright hleft]
  refine ⟨edge, ?_⟩
  rcases hstep with ⟨hsource, htarget⟩ | ⟨htarget, hsource⟩
  · left
    exact ⟨hsource.trans
        (radialSquareBlueSwitchAt_source_other k j hj edge hnorth).symm,
      htarget.trans
        (radialSquareBlueSwitchAt_target_other k j hj edge hsouth).symm⟩
  · right
    exact ⟨htarget.trans
        (radialSquareBlueSwitchAt_target_other k j hj edge hsouth).symm,
      hsource.trans
        (radialSquareBlueSwitchAt_source_other k j hj edge hnorth).symm⟩

end Undec.Core.Holant.Problem
