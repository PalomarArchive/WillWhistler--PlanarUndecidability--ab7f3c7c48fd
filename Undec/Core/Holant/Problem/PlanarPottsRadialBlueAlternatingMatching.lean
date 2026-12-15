module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueMapCode
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Alternating selections on the radial blue cycle

Two Boolean edge selections that alternate at every successor of a
single finite cycle agree everywhere or are complementary everywhere.
The radial tile's proved one-cycle successor makes this available for
its blue edges at every positive width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Blue edges in rows zero and one have one grid orientation; rows
two and three have the other. -/
def radialTileBlueVertical {k : ℕ} (slot : RadialTileSlot k) : Bool :=
  decide (slot.2.1.val < 2)

private theorem radialTileBlueVertical_initial_flip
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileBlueVertical (radialTileSlotNextPerm k hk slot) =
      !radialTileBlueVertical slot := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row <;>
    simp [radialTileBlueVertical, radialTileSlotNextPerm_apply,
      radialBandSlotNext] <;> split_ifs <;> norm_num

private theorem boolColour_swap_preserves
    {X : Type*} [DecidableEq X] (colour : X → Bool)
    (left right : X) (hcolour : colour left = colour right)
    (point : X) :
    colour (Equiv.swap left right point) = colour point := by
  by_cases hleft : point = left
  · subst point
    simpa only [Equiv.swap_apply_left] using hcolour.symm
  by_cases hright : point = right
  · subst point
    simpa only [Equiv.swap_apply_right] using hcolour
  rw [Equiv.swap_apply_of_ne_of_ne hleft hright]

/-- The target swaps joining the bands preserve the blue-edge
orientation. Thus the final one-cycle successor alternates it. -/
theorem radialTileBlueVertical_final_flip
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileBlueVertical (radialTileFinalPerm k hk slot) =
      !radialTileBlueVertical slot := by
  have htargets (t : ℕ) :
      radialTileBlueVertical
        (radialTileSpecialRightTarget k hk t) =
      radialTileBlueVertical
        (radialTileSpecialLeftTarget k hk t) := by
    by_cases hvalid : t + 1 < k
    · simp [radialTileBlueVertical,
        radialTileSpecialRightTarget,
        radialTileSpecialLeftTarget, hvalid]
    · simp [radialTileBlueVertical,
        radialTileSpecialRightTarget,
        radialTileSpecialLeftTarget, hvalid]
  have hprefix (t : ℕ) : ∀ point : RadialTileSlot k,
      radialTileBlueVertical
        (radialBandSwitchPrefix
          (radialTileSlotNextPerm k hk)
          (radialTileSpecialRightTarget k hk)
          (radialTileSpecialLeftTarget k hk) t point) =
        !radialTileBlueVertical point := by
    induction t with
    | zero =>
        intro point
        exact radialTileBlueVertical_initial_flip k hk point
    | succ t ih =>
        intro point
        change radialTileBlueVertical
          (Equiv.swap (radialTileSpecialRightTarget k hk t)
            (radialTileSpecialLeftTarget k hk t)
            (radialBandSwitchPrefix
              (radialTileSlotNextPerm k hk)
              (radialTileSpecialRightTarget k hk)
              (radialTileSpecialLeftTarget k hk) t point)) = _
        rw [boolColour_swap_preserves _ _ _ (htargets t)]
        exact ih point
  exact hprefix (k - 1) slot

private theorem alternating_eq_of_base
    {X : Type*} (next : X → X) (base : X)
    (hreach : ∀ x : X, ∃ n : ℕ, next^[n] base = x)
    (first second : X → Bool)
    (hfirst : ∀ x, first (next x) = !first x)
    (hsecond : ∀ x, second (next x) = !second x)
    (hbase : first base = second base) :
    first = second := by
  funext x
  obtain ⟨n, rfl⟩ := hreach x
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hfirst, hsecond, ih]

/-- Alternating selections on one successor orbit have exactly two
possible global phases. -/
theorem alternating_selection_eq_or_complement
    {X : Type*} (next : X → X) (base : X)
    (hreach : ∀ x : X, ∃ n : ℕ, next^[n] base = x)
    (first second : X → Bool)
    (hfirst : ∀ x, first (next x) = !first x)
    (hsecond : ∀ x, second (next x) = !second x) :
    first = second ∨ first = (fun x => !second x) := by
  by_cases hbase : first base = second base
  · exact Or.inl
      (alternating_eq_of_base next base hreach first second
        hfirst hsecond hbase)
  · let complement : X → Bool := fun x => !second x
    have hcomplement : ∀ x, complement (next x) = !complement x := by
      intro x
      dsimp [complement]
      rw [hsecond]
    have hbase' : first base = complement base := by
      dsimp [complement]
      cases hfirstBase : first base <;>
        cases hsecondBase : second base <;> simp_all
    exact Or.inr
      (alternating_eq_of_base next base hreach first complement
        hfirst hcomplement hbase')

/-- Every selection alternating along the physical radial blue
successor is one of the two phases of any fixed alternating reference
selection. -/
theorem radialTileBlueAlternatingSelection_cases
    (k : ℕ) (hk : 0 < k)
    (reference selected : RadialTileSlot k → Bool)
    (href : ∀ slot,
      reference (radialTileFinalPerm k hk slot) = !reference slot)
    (hselected : ∀ slot,
      selected (radialTileFinalPerm k hk slot) = !selected slot) :
    selected = reference ∨
      selected = (fun slot => !reference slot) := by
  let base : RadialTileSlot k :=
    (⟨0, hk⟩, (2, ⟨0, hk⟩))
  have hreach : ∀ slot : RadialTileSlot k,
      ∃ n : ℕ, (radialTileFinalPerm k hk)^[n] base = slot := by
    intro slot
    have hsame : (radialTileFinalPerm k hk).SameCycle base slot :=
      sameCycle_of_orbitCount_one
        (radialTileFinalPerm k hk)
        (radialTileSwitchPrefix_orbitCount_one k hk)
        base slot
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    refine ⟨n, ?_⟩
    simpa only [Equiv.Perm.iterate_eq_pow] using hn
  exact alternating_selection_eq_or_complement
    (radialTileFinalPerm k hk) base hreach
    selected reference hselected href

/-- A selection alternating along the radial blue cycle is exactly
the vertical orientation or the horizontal orientation. -/
theorem radialTileBlueAlternatingSelection_vertical_or_horizontal
    (k : ℕ) (hk : 0 < k)
    (selected : RadialTileSlot k → Bool)
    (hselected : ∀ slot,
      selected (radialTileFinalPerm k hk slot) = !selected slot) :
    selected = radialTileBlueVertical ∨
      selected = (fun slot => !radialTileBlueVertical slot) :=
  radialTileBlueAlternatingSelection_cases k hk
    radialTileBlueVertical selected
    (radialTileBlueVertical_final_flip k hk) hselected

/-- On a finite successor cycle, if half the outgoing edges are
selected and every vertex sees a selected incoming or outgoing edge,
then each vertex sees exactly one. -/
theorem halfBlueCover_forces_alternating
    {X : Type*} [Fintype X] [DecidableEq X]
    (next : Equiv.Perm X) (selected : Finset X)
    (hhalf : 2 * selected.card = Fintype.card X)
    (hcover : ∀ vertex : X,
      vertex ∈ selected ∨ next.symm vertex ∈ selected) :
    ∀ edge : X,
      next edge ∈ selected ↔ edge ∉ selected := by
  let targets := selected.image next
  have htargets : targets.card = selected.card :=
    Finset.card_image_of_injective selected next.injective
  have hcoverSet : selected ∪ targets = Finset.univ := by
    ext vertex
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcover vertex with hout | hin
    · exact Or.inl hout
    · exact Or.inr
        (Finset.mem_image.mpr
          ⟨next.symm vertex, hin, by simp⟩)
  have hcount := Finset.card_union_add_card_inter selected targets
  rw [hcoverSet, Finset.card_univ, htargets] at hcount
  have hinter : (selected ∩ targets).card = 0 := by omega
  have hdisjoint : Disjoint selected targets :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hinter)
  intro edge
  constructor
  · intro hnext hedge
    have htarget : next edge ∈ targets :=
      Finset.mem_image.mpr ⟨edge, hedge, rfl⟩
    exact (Finset.disjoint_left.mp hdisjoint) hnext htarget
  · intro hedge
    rcases hcover (next edge) with hout | hin
    · exact hout
    · exact False.elim (hedge (by simpa using hin))

/-- The radial tile's physical blue half is vertical or horizontal
once every blue-cycle vertex is incident to a selected blue edge.
This is the precise local counting condition supplied by all red
paths and absence of degree-one vertices. -/
theorem radialTileBlueHalf_vertical_or_horizontal
    (k : ℕ) (hk : 0 < k)
    (selected : Finset (RadialTileSlot k))
    (hhalf : 2 * selected.card = Fintype.card (RadialTileSlot k))
    (hcover : ∀ vertex : RadialTileSlot k,
      vertex ∈ selected ∨
        (radialTileFinalPerm k hk).symm vertex ∈ selected) :
    (fun slot => decide (slot ∈ selected)) = radialTileBlueVertical ∨
      (fun slot => decide (slot ∈ selected)) =
        (fun slot => !radialTileBlueVertical slot) := by
  have hflip (slot : RadialTileSlot k) :
      decide (radialTileFinalPerm k hk slot ∈ selected) =
        !decide (slot ∈ selected) := by
    have hiff := halfBlueCover_forces_alternating
      (radialTileFinalPerm k hk) selected hhalf hcover slot
    by_cases hslot : slot ∈ selected
    · have hnext : radialTileFinalPerm k hk slot ∉ selected :=
        fun h => hiff.mp h hslot
      simp [hslot, hnext]
    · have hnext : radialTileFinalPerm k hk slot ∈ selected :=
        hiff.mpr hslot
      simp [hslot, hnext]
  exact radialTileBlueAlternatingSelection_vertical_or_horizontal
    k hk (fun slot => decide (slot ∈ selected)) hflip

end Undec.Core.Holant.Problem
