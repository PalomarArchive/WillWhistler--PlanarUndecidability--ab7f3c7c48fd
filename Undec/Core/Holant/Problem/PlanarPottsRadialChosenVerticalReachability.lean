module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenVerticalDescent

/-!
# Boundary reachability in the vertical selected tile

Every slot has a red/blue path to a boundary port. The proof uses a
strict descent in band plus position, except when a selected seam
edge ends directly at a boundary port.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private def verticalRank {k : ℕ} (slot : RadialTileSlot k) : ℕ :=
  slot.1.val + slot.2.2.val

private theorem verticalConnected_trans
    (k : ℕ) (hk : 0 < k)
    (first middle last : RadialTileSlot k)
    (hfirst : radialTileChosenConnected k hk true first middle)
    (hlast : radialTileChosenConnected k hk true middle last) :
    radialTileChosenConnected k hk true first last :=
  Relation.EqvGen.trans _ _ _ hfirst hlast

private theorem verticalBoundary_rowZero_first
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true
        (⟨0, hk⟩, (0, position))
        (radialBoundaryPortSlot hk port) := by
  refine ⟨(2, position), ?_⟩
  have hslot : radialBoundaryPortSlot hk (2, position) =
      (⟨0, hk⟩, (0, position)) := by
    simp [radialBoundaryPortSlot]
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem verticalBoundary_rowTwo_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true
        (band, (2, ⟨0, hk⟩))
        (radialBoundaryPortSlot hk port) := by
  refine ⟨(1, band), ?_⟩
  have hslot : radialBoundaryPortSlot hk (1, band) =
      (band, (2, ⟨0, hk⟩)) := by
    simp [radialBoundaryPortSlot]
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem verticalBoundary_rowThree_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true
        (band, (3, ⟨0, hk⟩))
        (radialBoundaryPortSlot hk port) := by
  let index : Fin k := ⟨k - band.val - 1, by have := band.isLt; omega⟩
  refine ⟨(3, index), ?_⟩
  have hslot : radialBoundaryPortSlot hk (3, index) =
      (band, (3, ⟨0, hk⟩)) := by
    apply Prod.ext
    · apply Fin.ext
      simp [radialBoundaryPortSlot, index]
      have := band.isLt
      omega
    · simp [radialBoundaryPortSlot]
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem verticalBoundary_rowOne_k1
    (band position : Fin 1) :
    ∃ port : RadialBoundaryPort 1,
      radialTileChosenConnected 1 (by decide) true
        (band, (1, position))
        (radialBoundaryPortSlot (by decide) port) := by
  fin_cases band
  fin_cases position
  refine ⟨(0, 0), ?_⟩
  have hslot : radialBoundaryPortSlot (by decide) (0, (0 : Fin 1)) =
      ((0 : Fin 1), (1, (0 : Fin 1))) := by decide
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem verticalDescent_rowOne_positive
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hposition : 0 < position.val) :
    (∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true
        (band, (1, position))
        (radialBoundaryPortSlot hk port)) ∨
    ∃ next : RadialTileSlot k,
      verticalRank next < verticalRank (band, (1, position)) ∧
      radialTileChosenConnected k hk true (band, (1, position)) next := by
  by_cases hregular : position.val + 1 < k
  · let third : RadialTileSlot k := (band, (3, position))
    let second : RadialTileSlot k := (band, (2, position))
    let prior : RadialTileSlot k :=
      (band, (0, ⟨position.val - 1, by omega⟩))
    have hblue : radialTileChosenConnected k hk true
        (band, (1, position)) third := by
      simpa only [third,
        radialTileChosenVertical_rowOne_regular_positive
          k hk band position hposition hregular] using
        radialTileChosenConnected_blue k hk true (band, (1, position))
    have hred : radialTileChosenConnected k hk true third second := by
      simpa only [third, second,
        radialTileRedSlotPairing_rowThree_positivePosition
          k hk band position hposition] using
        radialTileChosenConnected_red k hk true third
    have hback : radialTileChosenConnected k hk true second prior := by
      simpa only [second, prior,
        radialTileChosenVertical_rowTwo_positivePosition
          k hk band position hposition] using
        radialTileChosenConnected_blue k hk true second
    refine Or.inr ⟨prior, ?_, ?_⟩
    · dsimp [verticalRank, prior]
      omega
    · exact verticalConnected_trans k hk _ third _ hblue
        (verticalConnected_trans k hk _ second _ hred hback)
  · have hlast : position.val = k - 1 := by
      have := position.isLt
      omega
    have hpositionLast : position = ⟨k - 1, by omega⟩ :=
      Fin.ext hlast
    by_cases hnonfinal : band.val + 1 < k
    · have hblue := radialTileChosenVertical_rowOne_last_nonfinal
        k hk band hnonfinal
      have hjoin : radialTileChosenConnected k hk true
          (band, (1, position))
          (⟨band.val + 1, hnonfinal⟩, (3, ⟨0, hk⟩)) := by
        rw [hpositionLast]
        simpa only [hblue] using
          radialTileChosenConnected_blue k hk true
            (band, (1, ⟨k - 1, by omega⟩))
      obtain ⟨port, hport⟩ := verticalBoundary_rowThree_zero
        k hk ⟨band.val + 1, hnonfinal⟩
      exact Or.inl ⟨port,
        verticalConnected_trans k hk _ _ _ hjoin hport⟩
    · have hband : band.val = k - 1 := by
        have := band.isLt
        omega
      have hklarge : 1 < k := by omega
      let third : RadialTileSlot k := (band, (3, position))
      let second : RadialTileSlot k := (band, (2, position))
      let prior : RadialTileSlot k :=
        (band, (0, ⟨position.val - 1, by omega⟩))
      have hblue : radialTileChosenConnected k hk true
          (band, (1, position)) third := by
        simpa only [third, hpositionLast,
          radialTileChosenVertical_rowOne_last_final
            k hk band hband hklarge] using
          radialTileChosenConnected_blue k hk true
            (band, (1, ⟨k - 1, by omega⟩))
      have hred : radialTileChosenConnected k hk true third second := by
        simpa only [third, second,
          radialTileRedSlotPairing_rowThree_positivePosition
            k hk band position hposition] using
          radialTileChosenConnected_red k hk true third
      have hback : radialTileChosenConnected k hk true second prior := by
        simpa only [second, prior,
          radialTileChosenVertical_rowTwo_positivePosition
            k hk band position hposition] using
          radialTileChosenConnected_blue k hk true second
      refine Or.inr ⟨prior, ?_, ?_⟩
      · dsimp [verticalRank, prior]
        omega
      · exact verticalConnected_trans k hk _ third _ hblue
          (verticalConnected_trans k hk _ second _ hred hback)

/-- A slot is already boundary-connected, or one can move within its
selected component to a slot of smaller band-plus-position rank. -/
private theorem radialTileChosenVertical_boundaryOrDescent
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    (∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true slot
        (radialBoundaryPortSlot hk port)) ∨
    ∃ next : RadialTileSlot k,
      verticalRank next < verticalRank slot ∧
      radialTileChosenConnected k hk true slot next := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row
  · by_cases hband : band.val = 0
    · have hfirst : band = ⟨0, hk⟩ := Fin.ext hband
      subst band
      exact Or.inl (verticalBoundary_rowZero_first k hk position)
    · have hpositive : 0 < band.val := by omega
      let prior : RadialTileSlot k :=
        (⟨band.val - 1, by omega⟩, (1, position))
      have hstep : radialTileChosenConnected k hk true
          (band, (0, position)) prior := by
        simpa only [prior,
          radialTileRedSlotPairing_rowZero_positiveBand
            k hk band position hpositive] using
          radialTileChosenConnected_red k hk true (band, (0, position))
      exact Or.inr ⟨prior, by dsimp [verticalRank, prior]; omega, hstep⟩
  · by_cases hzero : position.val = 0
    · by_cases hkone : k = 1
      · subst k
        exact Or.inl (verticalBoundary_rowOne_k1 band position)
      · have hklarge : 1 < k := by omega
        have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
        let second : RadialTileSlot k := (band, (2, ⟨0, hk⟩))
        have hblue : radialTileChosenConnected k hk true
            (band, (1, position)) second := by
          simpa only [hpos, second,
            radialTileChosenVertical_rowOne_regular_zero
              k hk band hklarge] using
            radialTileChosenConnected_blue k hk true
              (band, (1, ⟨0, hk⟩))
        obtain ⟨port, hport⟩ := verticalBoundary_rowTwo_zero k hk band
        exact Or.inl ⟨port,
          verticalConnected_trans k hk _ second _ hblue hport⟩
    · exact verticalDescent_rowOne_positive k hk band position (by omega)
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact Or.inl (verticalBoundary_rowTwo_zero k hk band)
    · have hpositive : 0 < position.val := by omega
      let prior : RadialTileSlot k :=
        (band, (0, ⟨position.val - 1, by omega⟩))
      have hstep : radialTileChosenConnected k hk true
          (band, (2, position)) prior := by
        simpa only [prior,
          radialTileChosenVertical_rowTwo_positivePosition
            k hk band position hpositive] using
          radialTileChosenConnected_blue k hk true (band, (2, position))
      exact Or.inr ⟨prior, by dsimp [verticalRank, prior]; omega, hstep⟩
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact Or.inl (verticalBoundary_rowThree_zero k hk band)
    · have hpositive : 0 < position.val := by omega
      let second : RadialTileSlot k := (band, (2, position))
      let prior : RadialTileSlot k :=
        (band, (0, ⟨position.val - 1, by omega⟩))
      have hred : radialTileChosenConnected k hk true
          (band, (3, position)) second := by
        simpa only [second,
          radialTileRedSlotPairing_rowThree_positivePosition
            k hk band position hpositive] using
          radialTileChosenConnected_red k hk true (band, (3, position))
      have hblue : radialTileChosenConnected k hk true second prior := by
        simpa only [second, prior,
          radialTileChosenVertical_rowTwo_positivePosition
            k hk band position hpositive] using
          radialTileChosenConnected_blue k hk true second
      exact Or.inr ⟨prior, by dsimp [verticalRank, prior]; omega,
        verticalConnected_trans k hk _ second _ hred hblue⟩

/-- Every vertical selected tile component reaches a boundary port. -/
theorem radialTileChosenVertical_reaches_boundary
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk true slot
        (radialBoundaryPortSlot hk port) := by
  have hstrong : ∀ rank : ℕ, ∀ slot : RadialTileSlot k,
      verticalRank slot = rank →
      ∃ port : RadialBoundaryPort k,
        radialTileChosenConnected k hk true slot
          (radialBoundaryPortSlot hk port) := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
        intro slot hrank
        rcases radialTileChosenVertical_boundaryOrDescent k hk slot with
          ⟨port, hport⟩ | ⟨next, hless, hnext⟩
        · exact ⟨port, hport⟩
        · have hlt : verticalRank next < rank := by omega
          obtain ⟨port, hport⟩ := ih _ hlt next rfl
          exact ⟨port,
            verticalConnected_trans k hk slot next _ hnext hport⟩
  exact hstrong (verticalRank slot) slot rfl

end Undec.Core.Holant.Problem
