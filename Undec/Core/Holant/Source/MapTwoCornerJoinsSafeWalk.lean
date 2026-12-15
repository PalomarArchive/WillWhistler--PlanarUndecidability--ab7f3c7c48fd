module

public import Undec.Core.Holant.Source.MapVertexCornerSafeFaceWalkExact

/-!
# A protected face walk through two successive corner joins

If every positive visit of an old face arc avoids the rotation targets
of four specified corners, the first target swap preserves the arc.
The second target swap may move its own targets among the first pair,
but the same four-target avoidance still protects the arc. This is a
generic map statement independent of a particular gadget.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

private theorem ne_swap_of_ne_three
    {α : Type*} [DecidableEq α]
    (visited first second target : α)
    (hfirst : visited ≠ first)
    (hsecond : visited ≠ second)
    (htarget : visited ≠ target) :
    visited ≠ Equiv.swap first second target := by
  by_cases htargetFirst : target = first
  · rw [htargetFirst, Equiv.swap_apply_left]
    exact hsecond
  by_cases htargetSecond : target = second
  · rw [htargetSecond, Equiv.swap_apply_right]
    exact hfirst
  rw [Equiv.swap_apply_of_ne_of_ne htargetFirst htargetSecond]
  exact htarget

/-- Two corner joins leave a protected literal face arc pointwise
unchanged. The four corners need not be distinct; only the actual
visited face darts must avoid their four original rotation targets. -/
theorem twoCornerJoins_faceRotation_iterate_eq_of_safeWalk
    (code : MapCode) (hwell : code.WellFormed)
    (first second third fourth start : Fin code.dartCount)
    (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (code.faceRotation^[step]) start ≠ code.rotation first ∧
      (code.faceRotation^[step]) start ≠ code.rotation second ∧
      (code.faceRotation^[step]) start ≠ code.rotation third ∧
      (code.faceRotation^[step]) start ≠ code.rotation fourth) :
    ((((code.joinVertexCorners first second).joinVertexCorners
      third fourth).faceRotation)^[count]) start =
        (code.faceRotation^[count]) start := by
  let joined := code.joinVertexCorners first second
  have hwellJoined : joined.WellFormed :=
    code.joinVertexCorners_wellFormed hwell first second
  have hfirstWalk : ∀ step : ℕ, step ≤ count →
      (joined.faceRotation^[step]) start =
        (code.faceRotation^[step]) start := by
    intro step hstep
    exact code.joinVertexCorners_faceRotation_iterate_eq_of_safeWalk
      hwell first second start step
      (by
        intro visit hpositive hvisit
        exact ⟨(havoids visit hpositive (by omega)).1,
          (havoids visit hpositive (by omega)).2.1⟩)
  have hsecondAvoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (joined.faceRotation^[step]) start ≠ joined.rotation third ∧
      (joined.faceRotation^[step]) start ≠ joined.rotation fourth := by
    intro step hpositive hstep
    rw [hfirstWalk step hstep]
    obtain ⟨hfirst, hsecond, hthird, hfourth⟩ :=
      havoids step hpositive hstep
    constructor
    · change (code.faceRotation^[step]) start ≠
        Equiv.swap (code.rotation first) (code.rotation second)
          (code.rotation third)
      exact ne_swap_of_ne_three _ _ _ _ hfirst hsecond hthird
    · change (code.faceRotation^[step]) start ≠
        Equiv.swap (code.rotation first) (code.rotation second)
          (code.rotation fourth)
      exact ne_swap_of_ne_three _ _ _ _ hfirst hsecond hfourth
  exact (joined.joinVertexCorners_faceRotation_iterate_eq_of_safeWalk
    hwellJoined third fourth start count hsecondAvoids).trans
      (hfirstWalk count le_rfl)

end Undec.Core.Holant.Source.MapCode
