module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenHorizontalDescent

/-!
# Boundary reachability in the horizontal selected tile

Every horizontal selected component reaches a boundary port. The
descent rank is `band * k + position`: regular row-one steps move to a
lower band, while row-two and row-three steps lower the position.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private def horizontalRank {k : ℕ} (slot : RadialTileSlot k) : ℕ :=
  slot.1.val * k + slot.2.2.val

private theorem horizontalConnected_trans
    (k : ℕ) (hk : 0 < k)
    (first middle last : RadialTileSlot k)
    (hfirst : radialTileChosenConnected k hk false first middle)
    (hlast : radialTileChosenConnected k hk false middle last) :
    radialTileChosenConnected k hk false first last :=
  Relation.EqvGen.trans _ _ _ hfirst hlast

private theorem horizontalBoundary_rowZero_first
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false
        (⟨0, hk⟩, (0, position))
        (radialBoundaryPortSlot hk port) := by
  refine ⟨(2, position), ?_⟩
  have hslot : radialBoundaryPortSlot hk (2, position) =
      (⟨0, hk⟩, (0, position)) := by
    simp [radialBoundaryPortSlot]
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem horizontalBoundary_rowTwo_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false
        (band, (2, ⟨0, hk⟩))
        (radialBoundaryPortSlot hk port) := by
  refine ⟨(1, band), ?_⟩
  have hslot : radialBoundaryPortSlot hk (1, band) =
      (band, (2, ⟨0, hk⟩)) := by
    simp [radialBoundaryPortSlot]
  rw [hslot]
  exact Relation.EqvGen.refl _

private theorem horizontalBoundary_rowThree_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false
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

private theorem horizontalDescent_rowOne_regular
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hregular : position.val + 1 < k) :
    (∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false
        (band, (1, position))
        (radialBoundaryPortSlot hk port)) ∨
    ∃ next : RadialTileSlot k,
      horizontalRank next < horizontalRank (band, (1, position)) ∧
      radialTileChosenConnected k hk false (band, (1, position)) next := by
  let nextPosition : Fin k := ⟨position.val + 1, hregular⟩
  have hpositive : 0 < nextPosition.val := by simp [nextPosition]
  let third : RadialTileSlot k := (band, (3, nextPosition))
  let second : RadialTileSlot k := (band, (2, nextPosition))
  let first : RadialTileSlot k := (band, (0, nextPosition))
  have hblue : radialTileChosenConnected k hk false
      (band, (1, position)) third := by
    simpa only [third,
      radialTileChosenHorizontal_rowOne_regular
        k hk band position hregular] using
      radialTileChosenConnected_blue k hk false (band, (1, position))
  have hred : radialTileChosenConnected k hk false third second := by
    simpa only [third, second,
      radialTileRedSlotPairing_rowThree_positivePosition
        k hk band nextPosition hpositive] using
      radialTileChosenConnected_red k hk false third
  have hback : radialTileChosenConnected k hk false second first := by
    simpa only [second, first,
      radialTileChosenHorizontal_rowTwo k hk band nextPosition] using
      radialTileChosenConnected_blue k hk false second
  have hprefix : radialTileChosenConnected k hk false
      (band, (1, position)) first :=
    horizontalConnected_trans k hk _ third _ hblue
      (horizontalConnected_trans k hk _ second _ hred hback)
  by_cases hband : band.val = 0
  · have hfirst : band = ⟨0, hk⟩ := Fin.ext hband
    obtain ⟨port, hport⟩ :=
      horizontalBoundary_rowZero_first k hk nextPosition
    have hport' : radialTileChosenConnected k hk false first
        (radialBoundaryPortSlot hk port) := by
      simpa only [first, hfirst] using hport
    exact Or.inl ⟨port,
      horizontalConnected_trans k hk _ first _ hprefix hport'⟩
  · have hpositiveBand : 0 < band.val := by omega
    let lower : RadialTileSlot k :=
      (⟨band.val - 1, by omega⟩, (1, nextPosition))
    have hred' : radialTileChosenConnected k hk false first lower := by
      simpa only [first, lower,
        radialTileRedSlotPairing_rowZero_positiveBand
          k hk band nextPosition hpositiveBand] using
        radialTileChosenConnected_red k hk false first
    refine Or.inr ⟨lower, ?_, ?_⟩
    · dsimp [horizontalRank, lower, nextPosition]
      have hmul : band.val * k = (band.val - 1) * k + k := by
        have hbandEq : band.val = (band.val - 1) + 1 := by omega
        calc
          band.val * k = ((band.val - 1) + 1) * k :=
            congrArg (fun value => value * k) hbandEq
          _ = (band.val - 1) * k + k := by simp [Nat.add_mul]
      rw [hmul]
      omega
    · exact horizontalConnected_trans k hk _ first _ hprefix hred'

/-- A slot is boundary-connected, or has a lower-rank slot in the
same horizontal selected component. -/
private theorem radialTileChosenHorizontal_boundaryOrDescent
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    (∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false slot
        (radialBoundaryPortSlot hk port)) ∨
    ∃ next : RadialTileSlot k,
      horizontalRank next < horizontalRank slot ∧
      radialTileChosenConnected k hk false slot next := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row
  · by_cases hband : band.val = 0
    · have hfirst : band = ⟨0, hk⟩ := Fin.ext hband
      subst band
      exact Or.inl (horizontalBoundary_rowZero_first k hk position)
    · have hpositive : 0 < band.val := by omega
      let prior : RadialTileSlot k :=
        (⟨band.val - 1, by omega⟩, (1, position))
      have hstep : radialTileChosenConnected k hk false
          (band, (0, position)) prior := by
        simpa only [prior,
          radialTileRedSlotPairing_rowZero_positiveBand
            k hk band position hpositive] using
          radialTileChosenConnected_red k hk false (band, (0, position))
      refine Or.inr ⟨prior, ?_, hstep⟩
      dsimp [horizontalRank, prior]
      have hmul : band.val * k = (band.val - 1) * k + k := by
        have hbandEq : band.val = (band.val - 1) + 1 := by omega
        calc
          band.val * k = ((band.val - 1) + 1) * k :=
            congrArg (fun value => value * k) hbandEq
          _ = (band.val - 1) * k + k := by simp [Nat.add_mul]
      rw [hmul]
      omega
  · by_cases hregular : position.val + 1 < k
    · exact horizontalDescent_rowOne_regular k hk band position hregular
    · have hlast : position.val = k - 1 := by
        have := position.isLt
        omega
      have hposition : position = ⟨k - 1, by omega⟩ := Fin.ext hlast
      let third : RadialTileSlot k := (band, (3, ⟨0, hk⟩))
      have hblue : radialTileChosenConnected k hk false
          (band, (1, position)) third := by
        simpa only [hposition, third,
          radialTileChosenHorizontal_rowOne_last k hk band] using
          radialTileChosenConnected_blue k hk false
            (band, (1, ⟨k - 1, by omega⟩))
      obtain ⟨port, hport⟩ := horizontalBoundary_rowThree_zero k hk band
      exact Or.inl ⟨port,
        horizontalConnected_trans k hk _ third _ hblue hport⟩
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact Or.inl (horizontalBoundary_rowTwo_zero k hk band)
    · have hpositive : 0 < position.val := by omega
      let third : RadialTileSlot k := (band, (3, position))
      let prior : RadialTileSlot k :=
        (band, (1, ⟨position.val - 1, by omega⟩))
      have hred : radialTileChosenConnected k hk false
          (band, (2, position)) third := by
        have hredForward : radialTileChosenConnected k hk false
            third (band, (2, position)) := by
          simpa only [third,
            radialTileRedSlotPairing_rowThree_positivePosition
              k hk band position hpositive] using
            radialTileChosenConnected_red k hk false third
        exact Relation.EqvGen.symm _ _ hredForward
      have hblue : radialTileChosenConnected k hk false third prior := by
        simpa only [third, prior,
          radialTileChosenHorizontal_rowThree_positive
            k hk band position hpositive] using
          radialTileChosenConnected_blue k hk false third
      refine Or.inr ⟨prior, ?_, ?_⟩
      · dsimp [horizontalRank, prior]
        omega
      · exact horizontalConnected_trans k hk _ third _ hred hblue
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact Or.inl (horizontalBoundary_rowThree_zero k hk band)
    · have hpositive : 0 < position.val := by omega
      let prior : RadialTileSlot k :=
        (band, (1, ⟨position.val - 1, by omega⟩))
      have hstep : radialTileChosenConnected k hk false
          (band, (3, position)) prior := by
        simpa only [prior,
          radialTileChosenHorizontal_rowThree_positive
            k hk band position hpositive] using
          radialTileChosenConnected_blue k hk false (band, (3, position))
      refine Or.inr ⟨prior, ?_, hstep⟩
      dsimp [horizontalRank, prior]
      omega

/-- Every horizontal selected tile component reaches a boundary port. -/
theorem radialTileChosenHorizontal_reaches_boundary
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk false slot
        (radialBoundaryPortSlot hk port) := by
  have hstrong : ∀ rank : ℕ, ∀ slot : RadialTileSlot k,
      horizontalRank slot = rank →
      ∃ port : RadialBoundaryPort k,
        radialTileChosenConnected k hk false slot
          (radialBoundaryPortSlot hk port) := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
        intro slot hrank
        rcases radialTileChosenHorizontal_boundaryOrDescent k hk slot with
          ⟨port, hport⟩ | ⟨next, hless, hnext⟩
        · exact ⟨port, hport⟩
        · have hlt : horizontalRank next < rank := by omega
          obtain ⟨port, hport⟩ := ih _ hlt next rfl
          exact ⟨port,
            horizontalConnected_trans k hk slot next _ hnext hport⟩
  exact hstrong (horizontalRank slot) slot rfl

end Undec.Core.Holant.Problem
