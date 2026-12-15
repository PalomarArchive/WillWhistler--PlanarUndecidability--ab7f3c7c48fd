module

public import Undec.Core.Holant.Source.MapTwoCornerJoinsSafeWalk
public import Undec.Core.Holant.Source.MapDisjointSumRightFaceWalk

/-!
# A cell's right face arc survives two left input attachments

The cell is initially disjoint from an arbitrary host. Attaching two
chosen cell input corners to two arbitrary host corners leaves a
right-side cell face arc pointwise intact when that old arc avoids the
two cell input rotation targets. No planarity claim is needed for this
local face-table equation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- Attach two right-summand cell inputs to two left-summand host
corners, keeping the original disjoint-sum dart numbering. -/
def disjointSumTwoInputJoin
    (host cell : MapCode)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond : Fin cell.dartCount) : MapCode :=
  let summed := host.disjointSum cell
  (summed.joinVertexCorners
    (finSumFinEquiv (Sum.inl hostFirst))
    (finSumFinEquiv (Sum.inr cellFirst))).joinVertexCorners
      (finSumFinEquiv (Sum.inl hostSecond))
      (finSumFinEquiv (Sum.inr cellSecond))

theorem disjointSumTwoInputJoin_wellFormed
    (host cell : MapCode)
    (hhost : host.WellFormed) (hcell : cell.WellFormed)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond : Fin cell.dartCount) :
    (host.disjointSumTwoInputJoin cell
      hostFirst hostSecond cellFirst cellSecond).WellFormed := by
  unfold disjointSumTwoInputJoin
  apply MapCode.joinVertexCorners_wellFormed
  apply MapCode.joinVertexCorners_wellFormed
  exact host.disjointSum_wellFormed cell hhost hcell

/-- The exact cell face walk remains literal after both input joins.
The host corners may coincide; the only geometric resource is
avoidance of the two cell input rotation targets by the right arc. -/
theorem disjointSumTwoInputJoin_rightFaceWalk
    (host cell : MapCode)
    (hhost : host.WellFormed) (hcell : cell.WellFormed)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond start : Fin cell.dartCount)
    (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (cell.faceRotation^[step]) start ≠ cell.rotation cellFirst ∧
      (cell.faceRotation^[step]) start ≠ cell.rotation cellSecond) :
    ((host.disjointSumTwoInputJoin cell
      hostFirst hostSecond cellFirst cellSecond).faceRotation^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr ((cell.faceRotation^[count]) start)) := by
  let summed := host.disjointSum cell
  have hsum : summed.WellFormed :=
    host.disjointSum_wellFormed cell hhost hcell
  let first : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl hostFirst :
      Fin host.dartCount ⊕ Fin cell.dartCount)
  let second : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr cellFirst :
      Fin host.dartCount ⊕ Fin cell.dartCount)
  let third : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl hostSecond :
      Fin host.dartCount ⊕ Fin cell.dartCount)
  let fourth : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr cellSecond :
      Fin host.dartCount ⊕ Fin cell.dartCount)
  let liftedStart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr start :
      Fin host.dartCount ⊕ Fin cell.dartCount)
  have havoidSum : ∀ step : ℕ, 0 < step → step ≤ count →
      (summed.faceRotation^[step]) liftedStart ≠ summed.rotation first ∧
      (summed.faceRotation^[step]) liftedStart ≠ summed.rotation second ∧
      (summed.faceRotation^[step]) liftedStart ≠ summed.rotation third ∧
      (summed.faceRotation^[step]) liftedStart ≠ summed.rotation fourth := by
    intro step hpositive hstep
    rw [host.disjointSum_faceRotation_iterate_right cell start step,
      host.disjointSum_rotation_left cell hostFirst,
      host.disjointSum_rotation_right cell cellFirst,
      host.disjointSum_rotation_left cell hostSecond,
      host.disjointSum_rotation_right cell cellSecond]
    have hcellAvoid := havoids step hpositive hstep
    constructor
    · intro heq
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    constructor
    · intro heq
      exact hcellAvoid.1
        (Sum.inr.inj (finSumFinEquiv.injective heq))
    constructor
    · intro heq
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    · intro heq
      exact hcellAvoid.2
        (Sum.inr.inj (finSumFinEquiv.injective heq))
  have htwo := summed.twoCornerJoins_faceRotation_iterate_eq_of_safeWalk
    hsum first second third fourth liftedStart count havoidSum
  exact htwo.trans
    (host.disjointSum_faceRotation_iterate_right cell start count)

end Undec.Core.Holant.Source.MapCode
