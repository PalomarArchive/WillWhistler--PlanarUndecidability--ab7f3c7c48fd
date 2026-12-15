module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenPortOrbit

/-!
# Contracting source-rotation leaf joins in the selected radial graph

The compact radial map has one two-valent vertex at each joined pair of
boundary leaves.  This file inserts such a vertex between the two port
slots of each source-rotation join and proves that it does not change
selected components.  The relation is written on typed vertices; its
comparison with the compact map's dart presentation is separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

abbrev RadialChosenLeafSite (code : MapCode) (k : ℕ) :=
  Fin code.dartCount × Fin k

def radialChosenLeafLeftPort
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    RadialChosenGlobalPort code k :=
  radialIndexedTilePortEquiv code hwell k (site, false)

def radialChosenLeafRightPort
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    RadialChosenGlobalPort code k :=
  radialIndexedTilePortEquiv code hwell k
    ((code.rotation site.1, site.2), true)

theorem radialChosenLeafPortPairing_left
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    radialIndexedTilePortPairing code hwell k
      (radialChosenLeafLeftPort code hwell k site) =
        radialChosenLeafRightPort code hwell k site := by
  exact radialIndexedTilePortPairing_left code hwell k site.1 site.2

theorem radialChosenLeafPortPairing_right
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    radialIndexedTilePortPairing code hwell k
      (radialChosenLeafRightPort code hwell k site) =
        radialChosenLeafLeftPort code hwell k site := by
  exact radialIndexedTilePortPairing_right code hwell k site.1 site.2

theorem radialChosenLeafPort_cases
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialChosenGlobalPort code k) :
    ∃ site : RadialChosenLeafSite code k,
      port = radialChosenLeafLeftPort code hwell k site ∨
        port = radialChosenLeafRightPort code hwell k site := by
  let indexed := (radialIndexedTilePortEquiv code hwell k).symm port
  have hport : radialIndexedTilePortEquiv code hwell k indexed = port :=
    (radialIndexedTilePortEquiv code hwell k).apply_symm_apply port
  rcases indexed with ⟨⟨dart, index⟩, side⟩
  cases side
  · exact ⟨(dart, index), Or.inl (by
      exact hport.symm)⟩
  · let prior := (code.rotationPermutation hwell).symm dart
    refine ⟨(prior, index), Or.inr ?_⟩
    have hrotate : code.rotation prior = dart := by
      simpa only [MapCode.rotationPermutation_apply] using
        (code.rotationPermutation hwell).apply_symm_apply dart
    change port = radialIndexedTilePortEquiv code hwell k
      ((code.rotation prior, index), true)
    rw [hrotate]
    exact hport.symm

abbrev RadialChosenLeafVertex (code : MapCode) (k : ℕ) :=
  RadialChosenGlobalSlot code k ⊕ RadialChosenLeafSite code k

def radialChosenLeafSlot
    (code : MapCode) (_hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialChosenGlobalPort code k) :
    RadialChosenLeafVertex code k :=
  .inl (radialChosenGlobalPortEmbed code k hk port)

/-- The selected relation before suppressing joined two-valent leaf
vertices. Interior tile edges are unchanged; each source join is
replaced by two selected red legs. -/
def radialChosenLeafStep
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenLeafVertex code k) : Prop :=
  (∃ a b : RadialChosenGlobalSlot code k,
    first = .inl a ∧ second = .inl b ∧
      a.1 = b.1 ∧
      radialTileChosenAdj k hk (phase a.1) a.2 b.2) ∨
  (∃ site : RadialChosenLeafSite code k,
    (first = radialChosenLeafSlot code hwell k hk
      (radialChosenLeafLeftPort code hwell k site) ∨
     first = radialChosenLeafSlot code hwell k hk
      (radialChosenLeafRightPort code hwell k site)) ∧
    second = .inr site)

def radialChosenLeafCollapse
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    RadialChosenLeafVertex code k → RadialChosenGlobalSlot code k
  | .inl slot => slot
  | .inr site =>
      radialChosenGlobalPortEmbed code k hk
        (radialChosenLeafLeftPort code hwell k site)

theorem radialChosenLeafCollapse_surjective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Surjective (radialChosenLeafCollapse code hwell k hk) := by
  intro slot
  exact ⟨.inl slot, rfl⟩

private theorem radialChosenLeaf_leftLeg
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (site : RadialChosenLeafSite code k) :
    Relation.EqvGen (radialChosenLeafStep code hwell k hk phase)
      (radialChosenLeafSlot code hwell k hk
        (radialChosenLeafLeftPort code hwell k site))
      (.inr site) := by
  exact Relation.EqvGen.rel _ _
    (Or.inr ⟨site, Or.inl rfl, rfl⟩)

private theorem radialChosenLeaf_rightLeg
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (site : RadialChosenLeafSite code k) :
    Relation.EqvGen (radialChosenLeafStep code hwell k hk phase)
      (radialChosenLeafSlot code hwell k hk
        (radialChosenLeafRightPort code hwell k site))
      (.inr site) := by
  exact Relation.EqvGen.rel _ _
    (Or.inr ⟨site, Or.inr rfl, rfl⟩)

private theorem radialChosenLeafCollapse_forward
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenLeafVertex code k)
    (hstep : radialChosenLeafStep code hwell k hk phase first second) :
    Relation.EqvGen (radialChosenGlobalSlotStep code hwell k hk phase)
      (radialChosenLeafCollapse code hwell k hk first)
      (radialChosenLeafCollapse code hwell k hk second) := by
  rcases hstep with ⟨a, b, rfl, rfl, ht, hlocal⟩ |
    ⟨site, (hleft | hright), rfl⟩
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨ht, hlocal⟩)
  · subst first
    exact Relation.EqvGen.refl _
  · subst first
    exact Relation.EqvGen.rel _ _
      (Or.inr ⟨radialChosenLeafRightPort code hwell k site,
        rfl, congrArg (radialChosenGlobalPortEmbed code k hk)
          (radialChosenLeafPortPairing_right code hwell k site).symm⟩)

private theorem radialChosenLeafCollapse_backward
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalSlot code k)
    (hstep : radialChosenGlobalSlotStep code hwell k hk phase first second) :
    ∃ a b : RadialChosenLeafVertex code k,
      radialChosenLeafCollapse code hwell k hk a = first ∧
      radialChosenLeafCollapse code hwell k hk b = second ∧
      Relation.EqvGen (radialChosenLeafStep code hwell k hk phase) a b := by
  rcases hstep with ⟨ht, hlocal⟩ | ⟨port, rfl, rfl⟩
  · refine ⟨.inl first, .inl second, rfl, rfl, ?_⟩
    exact Relation.EqvGen.rel _ _
      (Or.inl ⟨first, second, rfl, rfl, ht, hlocal⟩)
  · obtain ⟨site, hleft | hright⟩ :=
      radialChosenLeafPort_cases code hwell k port
    · subst port
      rw [radialChosenLeafPortPairing_left]
      refine ⟨radialChosenLeafSlot code hwell k hk
          (radialChosenLeafLeftPort code hwell k site),
        radialChosenLeafSlot code hwell k hk
          (radialChosenLeafRightPort code hwell k site),
        rfl, rfl, ?_⟩
      exact Relation.EqvGen.trans _ (.inr site) _
        (radialChosenLeaf_leftLeg code hwell k hk phase site)
        (radialChosenLeaf_rightLeg code hwell k hk phase site).symm
    · subst port
      rw [radialChosenLeafPortPairing_right]
      refine ⟨radialChosenLeafSlot code hwell k hk
          (radialChosenLeafRightPort code hwell k site),
        radialChosenLeafSlot code hwell k hk
          (radialChosenLeafLeftPort code hwell k site),
        rfl, rfl, ?_⟩
      exact Relation.EqvGen.trans _ (.inr site) _
        (radialChosenLeaf_rightLeg code hwell k hk phase site)
        (radialChosenLeaf_leftLeg code hwell k hk phase site).symm

private theorem radialChosenLeafCollapse_toSlot
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (vertex : RadialChosenLeafVertex code k) :
    Relation.EqvGen (radialChosenLeafStep code hwell k hk phase)
      vertex (.inl (radialChosenLeafCollapse code hwell k hk vertex)) := by
  cases vertex with
  | inl slot => exact Relation.EqvGen.refl _
  | inr site =>
      exact (radialChosenLeaf_leftLeg code hwell k hk phase site).symm

private theorem radialChosenLeafCollapse_fibre
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenLeafVertex code k)
    (heq : radialChosenLeafCollapse code hwell k hk first =
      radialChosenLeafCollapse code hwell k hk second) :
    Relation.EqvGen (radialChosenLeafStep code hwell k hk phase)
      first second := by
  exact Relation.EqvGen.trans _
    (.inl (radialChosenLeafCollapse code hwell k hk first)) _
      (radialChosenLeafCollapse_toSlot code hwell k hk phase first)
      (heq ▸ (radialChosenLeafCollapse_toSlot
        code hwell k hk phase second).symm)

/-- Suppressing all joined two-valent leaf vertices preserves the
selected component quotient. This does not depend on the source map
being simple or on a topological embedding. -/
@[no_expose]
noncomputable def radialChosenLeafComponentEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool) :
    FiniteRelation.ClosureQuotient
      (radialChosenLeafStep code hwell k hk phase) ≃
    FiniteRelation.ClosureQuotient
      (radialChosenGlobalSlotStep code hwell k hk phase) :=
  FiniteRelation.closureQuotientEquivOfSurjective
    (radialChosenLeafStep code hwell k hk phase)
    (radialChosenGlobalSlotStep code hwell k hk phase)
    (radialChosenLeafCollapse code hwell k hk)
    (radialChosenLeafCollapse_surjective code hwell k hk)
    (radialChosenLeafCollapse_forward code hwell k hk phase)
    (radialChosenLeafCollapse_backward code hwell k hk phase)
    (radialChosenLeafCollapse_fibre code hwell k hk phase)

theorem radialChosenLeafComponentCount_rank
    (input : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (RadialEdgeRepresentative input.val)) :
    (Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenLeafStep input.val input.property.1 k hk
        (fun tile => decide (tile ∈ verticalTiles)))) : ℤ) =
      (k : ℤ) *
        ((input.val.vertexCount : ℤ) -
          2 * (planarPottsSubsetGraphicRank input
            (radialChosenRepresentativeDarts input.val verticalTiles) : ℤ) +
          ((radialChosenRepresentativeDarts input.val verticalTiles).card : ℤ)) := by
  have hcount := Nat.card_congr
    (radialChosenLeafComponentEquiv input.val input.property.1 k hk
      (fun tile => decide (tile ∈ verticalTiles)))
  have hrank := radialChosenGlobalSlotComponentCount_rank
    input k hk verticalTiles
  have hcountInt :
      (Nat.card (FiniteRelation.ClosureQuotient
        (radialChosenLeafStep input.val input.property.1 k hk
          (fun tile => decide (tile ∈ verticalTiles)))) : ℤ) =
      (Nat.card (FiniteRelation.ClosureQuotient
        (radialChosenGlobalSlotStep input.val input.property.1 k hk
          (fun tile => decide (tile ∈ verticalTiles)))) : ℤ) := by
    exact_mod_cast hcount
  exact hcountInt.trans hrank

end Undec.Core.Holant.Problem
