module

public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents
public import Undec.Core.Holant.Source.PermutationEulerPairRemovalPlane
public import Undec.Core.Holant.Source.MapPermutations

/-!
# Darts of a selected Potts edge set

An undirected edge is stored by its smaller dart. The partial boundary
pairing needs both darts of every selected edge. This module proves the
two presentations have exactly the expected cardinalities, including
loops and parallel edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Both darts of every selected edge occurrence. -/
def planarPottsSelectedDarts (code : MapCode)
    (selected : Finset (Fin code.dartCount)) :
    Finset (Fin code.dartCount) :=
  selected ∪ selected.image code.pairing

theorem mem_planarPottsSelectedDarts_iff
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (dart : Fin code.dartCount) :
    dart ∈ planarPottsSelectedDarts code selected ↔
      dart ∈ selected ∨ code.pairing dart ∈ selected := by
  simp only [planarPottsSelectedDarts, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (hselected | ⟨other, hother, hpair⟩)
    · exact Or.inl hselected
    · right
      have hback : code.pairing dart = other := by
        calc
          code.pairing dart =
              code.pairing (code.pairing other) :=
                congrArg code.pairing hpair.symm
          _ = other := hwell.2.1 other
      simpa only [hback] using hother
  · rintro (hselected | hmate)
    · exact Or.inl hselected
    · right
      exact ⟨code.pairing dart, hmate, hwell.2.1 dart⟩

theorem planarPottsSelectedDarts_pair_stable
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (dart : Fin code.dartCount) :
    code.pairing dart ∈ planarPottsSelectedDarts code selected ↔
      dart ∈ planarPottsSelectedDarts code selected := by
  rw [mem_planarPottsSelectedDarts_iff code hwell selected,
    mem_planarPottsSelectedDarts_iff code hwell selected,
    hwell.2.1 dart]
  exact or_comm

/-- A representative set contains exactly one endpoint of each selected
edge, so adjoining its paired image doubles its cardinality. -/
theorem planarPottsSelectedDarts_card
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives code) :
    (planarPottsSelectedDarts code selected).card = 2 * selected.card := by
  have hdisjoint : Disjoint selected (selected.image code.pairing) := by
    apply Finset.disjoint_left.mpr
    intro first hfirst hfirstImage
    obtain ⟨second, hsecond, hpair⟩ := Finset.mem_image.mp hfirstImage
    have hfirstLt : first < code.pairing first := by
      exact (Finset.mem_filter.mp (hselected hfirst)).2
    have hsecondLt : second < code.pairing second := by
      exact (Finset.mem_filter.mp (hselected hsecond)).2
    have hback := congrArg code.pairing hpair
    rw [hwell.2.1 second] at hback
    have hreverse : code.pairing first = second := hback.symm
    have hfirstLt' : first < second := by
      simpa only [hreverse] using hfirstLt
    have hsecondLt' : second < first := by
      simpa only [hpair] using hsecondLt
    exact (lt_asymm hfirstLt' hsecondLt')
  have hinjective : Function.Injective code.pairing :=
    hwell.2.1.injective
  simp only [planarPottsSelectedDarts,
    Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective _ hinjective]
  omega

/-- The selected-dart partial pairing fixes unselected edge endpoints. -/
noncomputable def planarPottsPartialPairing
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount)) :
    Equiv.Perm (Fin code.dartCount) :=
  partialInvolution (code.pairingPermutation hwell)
    (code.pairingPermutation_mul_self hwell)
    (planarPottsSelectedDarts code selected)
    (planarPottsSelectedDarts_pair_stable code hwell selected)

theorem planarPottsPartialPairing_support_card_half
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives code) :
    (planarPottsPartialPairing code hwell selected).support.card / 2 =
      selected.card := by
  rw [planarPottsPartialPairing,
    partialInvolution_support _ _
      (code.pairingPermutation_ne hwell)
      (planarPottsSelectedDarts code selected)
      (planarPottsSelectedDarts_pair_stable code hwell selected),
    planarPottsSelectedDarts_card code hwell selected hselected]
  omega

end Undec.Core.Holant.Problem
