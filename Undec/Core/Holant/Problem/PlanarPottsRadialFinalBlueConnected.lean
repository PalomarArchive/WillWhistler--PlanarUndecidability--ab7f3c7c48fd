module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSwitchPrefixGraph

/-!
# The final typed radial blue graph is connected

At the full prefix `t=k−1`, the checked successor has one orbit, and
every successor step is a physical edge of the simultaneously edited
typed graph. Therefore all typed blue halves lie in one physical
component. This conclusion needs only successor-to-edge coverage;
it does not claim reverse coverage or a numbered plane-map writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation

noncomputable local instance (k : ℕ) : Fintype (RadialSquareHalf k) :=
  Fintype.ofFinite _

noncomputable local instance (k : ℕ) : Fintype (RadialSquareBlueEdge k) :=
  Fintype.ofFinite _

theorem sameCycle_of_orbitCount_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (hcount : orbitCount permutation = 1)
    (first second : α) :
    permutation.SameCycle first second := by
  classical
  letI : Fintype (OrbitQuotient permutation) := Fintype.ofFinite _
  have hcard : Fintype.card (OrbitQuotient permutation) = 1 := by
    rw [← Nat.card_eq_fintype_card, card_orbitQuotient]
    exact hcount
  obtain ⟨onlyOrbit, hsingle⟩ := Fintype.card_eq_one_iff.mp hcard
  have hq : (⟦first⟧ : OrbitQuotient permutation) = ⟦second⟧ := by
    calc
      (⟦first⟧ : OrbitQuotient permutation) = onlyOrbit := hsingle _
      _ = (⟦second⟧ : OrbitQuotient permutation) := (hsingle _).symm
  exact Quotient.exact hq

/-- All blue halves of the final typed grid lie in one component,
including the degenerate width `k=1` with no special switches. -/
theorem radialSquareBluePrefixGraph_connected_final
    (k : ℕ) (hk : 0 < k) :
    ∀ first second : RadialSquareHalf k,
      ((radialSquareBluePrefixGraph k (k - 1)).selectedSetoid
        Finset.univ) first second := by
  classical
  letI : Fintype (RadialSquareHalf k) := Fintype.ofFinite _
  letI : Fintype (RadialSquareBlueEdge k) := Fintype.ofFinite _
  let permutation :=
    radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
      (radialTileSpecialRightTarget k hk)
      (radialTileSpecialLeftTarget k hk) (k - 1)
  let graph := radialSquareBluePrefixGraph k (k - 1)
  let colour (slot : RadialTileSlot k) :
      Quotient (graph.selectedSetoid Finset.univ) :=
    ⟦radialTileSlotHalf slot⟧
  have hinvariant (slot : RadialTileSlot k) :
      colour (permutation slot) = colour slot := by
    have hadj := radialTileSwitchPrefix_blue_adjacent
      k hk (k - 1) (by omega) slot
    rcases hadj with ⟨edge, ⟨hsource, htarget⟩ |
      ⟨htarget, hsource⟩⟩
    · apply Quotient.sound
      apply Relation.EqvGen.symm
      apply Relation.EqvGen.rel
      exact ⟨edge, Finset.mem_univ edge, hsource, htarget⟩
    · apply Quotient.sound
      apply Relation.EqvGen.rel
      exact ⟨edge, Finset.mem_univ edge, hsource, htarget⟩
  intro first second
  obtain ⟨firstSlot, rfl⟩ :=
    (radialTileSlotHalf_bijective k hk).2 first
  obtain ⟨secondSlot, rfl⟩ :=
    (radialTileSlotHalf_bijective k hk).2 second
  have hsame : permutation.SameCycle firstSlot secondSlot :=
    sameCycle_of_orbitCount_one permutation
      (radialTileSwitchPrefix_orbitCount_one k hk)
      firstSlot secondSlot
  have hclasses := colouring_eq_of_sameCycle permutation
    colour hinvariant hsame
  exact Quotient.exact hclasses

/-- The final typed blue graph has exactly one component. -/
theorem radialSquareBluePrefixGraph_componentCount_one
    (k : ℕ) (hk : 0 < k) :
    (radialSquareBluePrefixGraph k (k - 1)).componentCount
      Finset.univ = 1 := by
  classical
  unfold EdgeOccurrenceGraph.componentCount
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟦radialBandTop k 0 hk⟧, ?_⟩
  intro orbit
  refine Quotient.inductionOn orbit ?_
  intro half
  apply Quotient.sound
  exact radialSquareBluePrefixGraph_connected_final k hk
    half (radialBandTop k 0 hk)

end Undec.Core.Holant.Problem
