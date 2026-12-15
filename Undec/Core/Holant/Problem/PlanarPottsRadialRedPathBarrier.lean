module

public import Mathlib.Tactic

/-!
# Cardinality barrier for stretched red paths

At an internal degree-two path vertex, avoiding degree one forces
the two adjacent path edges to have the same selection state. Thus
each red path is selected entirely or omitted entirely. If the
target degree uses all red edges plus half the blue edges, and each
red path is longer than half the blue edge count, no red path can be
omitted.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

/-- Equal selection states at every consecutive pair of path edges
make the selection constant along the full path. -/
theorem redPathSelection_constant
    (length : ℕ) (selected : Fin (length + 1) → Bool)
    (hadjacent : ∀ index : Fin length,
      selected ⟨index.val, by omega⟩ =
        selected ⟨index.val + 1, by omega⟩) :
    ∀ index, selected index =
      selected ⟨0, Nat.succ_pos length⟩ := by
  intro index
  have hposition : ∀ position : ℕ,
      (h : position < length + 1) →
        selected ⟨position, h⟩ =
          selected ⟨0, Nat.succ_pos length⟩ := by
    intro position
    induction position with
    | zero => intro _; rfl
    | succ position ih =>
        intro h
        have hprevious : position < length + 1 := by omega
        have hstep : position < length := by omega
        have hlocal := hadjacent ⟨position, hstep⟩
        change selected ⟨position, hprevious⟩ =
          selected ⟨position + 1, h⟩ at hlocal
        exact hlocal.symm.trans (ih hprevious)
  exact hposition index.val index.isLt

/-- Missing every edge in one distinguished red path leaves at least
`length` red occurrences unselected. -/
theorem redPathMissing_card_le
    {Path : Type*} [Fintype Path] [DecidableEq Path]
    (length : ℕ) (selected : Finset (Path × Fin length))
    (path : Path)
    (hmissing : ∀ index : Fin length,
      (path, index) ∉ selected) :
    selected.card + length ≤ Fintype.card Path * length := by
  classical
  have hcomplement : length ≤
      ((Finset.univ : Finset (Path × Fin length)) \ selected).card := by
    have h := Finset.card_le_card_of_injOn
      (fun index : Fin length => (path, index))
      (s := (Finset.univ : Finset (Fin length)))
      (t := (Finset.univ : Finset (Path × Fin length)) \ selected)
      (by intro index _; simp [hmissing index])
      (by
        intro first _ second _ hpair
        exact congrArg Prod.snd hpair)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ selected)
  change ((Finset.univ : Finset (Path × Fin length)) \ selected).card +
      selected.card = Fintype.card (Path × Fin length) at hcard
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- If every red path is wholly selected or wholly omitted, the
selected-size equation forces every red edge to be selected. -/
theorem redPaths_all_selected_of_target_card
    {Path Blue : Type*}
    [Fintype Path] [DecidableEq Path]
    [Fintype Blue] [DecidableEq Blue]
    (length : ℕ)
    (red : Finset (Path × Fin length))
    (blue : Finset Blue)
    (hwhole : ∀ path : Path,
      (∀ index : Fin length, (path, index) ∈ red) ∨
        (∀ index : Fin length, (path, index) ∉ red))
    (hdegree : red.card + blue.card =
      Fintype.card Path * length + Fintype.card Blue / 2)
    (hlong : Fintype.card Blue / 2 < length)
    (hblueEven : Fintype.card Blue % 2 = 0) :
    red = Finset.univ := by
  classical
  by_contra hneq
  have hmissing : ∃ pair : Path × Fin length,
      pair ∉ red := by
    by_contra hnone
    apply hneq
    ext pair
    simp only [Finset.mem_univ, iff_true]
    exact not_not.mp ((not_exists.mp hnone) pair)
  obtain ⟨⟨path, index⟩, hnot⟩ := hmissing
  obtain hall | hnone := hwhole path
  · exact hnot (hall index)
  have hred := redPathMissing_card_le length red path hnone
  have hblue : blue.card ≤ Fintype.card Blue := Finset.card_le_univ blue
  omega

end Undec.Core.Holant.Problem
