module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeCode
public import Undec.Core.Holant.Source.MapFaceCycleIterate

/-!
# Protected old face arcs through one physical edge insertion

Adding an edge at two old corners changes face successors only when
an old face walk reaches one of their rotation targets. A walk whose
positive visits avoid both targets survives exactly on the old darts
of the enlarged map. This is a geometric statement independent of
any three-colouring interpretation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- One old face successor is unchanged when it avoids both corner
rotation targets. -/
theorem twoCornerEdge_faceRotation_old_of_avoids
    (code : MapCode) (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : code.faceRotation dart ≠ code.rotation first)
    (hsecond : code.faceRotation dart ≠ code.rotation second) :
    (twoCornerEdgeMapCode code first second).faceRotation
      (pendantOldDart code dart) =
    pendantOldDart code (code.faceRotation dart) := by
  have hpairFirst : code.pairing dart ≠ first := by
    intro heq
    exact hfirst (by simp [MapCode.faceRotation, heq])
  have hpairSecond : code.pairing dart ≠ second := by
    intro heq
    exact hsecond (by simp [MapCode.faceRotation, heq])
  change twoCornerEdgeRotation code first second
      (appendedPairing code (pendantOldDart code dart)) = _
  rw [appendedPairing_old]
  exact twoCornerEdgeRotation_old_other code hwell first second
    (code.pairing dart) hpairFirst hpairSecond

/-- Every prefix of a protected old face arc survives a two-corner
edge insertion, pointwise and with the same step count. -/
theorem twoCornerEdge_faceRotation_iterate_old_of_avoids
    (code : MapCode) (hwell : code.WellFormed)
    (first second start : Fin code.dartCount) (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (code.faceRotation^[step]) start ≠ code.rotation first ∧
      (code.faceRotation^[step]) start ≠ code.rotation second) :
    (((twoCornerEdgeMapCode code first second).faceRotation)^[count])
      (pendantOldDart code start) =
    pendantOldDart code ((code.faceRotation^[count]) start) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have hsmall : ∀ step : ℕ, 0 < step → step ≤ count →
          (code.faceRotation^[step]) start ≠ code.rotation first ∧
          (code.faceRotation^[step]) start ≠ code.rotation second := by
        intro step hpositive hle
        exact havoids step hpositive (by omega)
      have hprev := ih hsmall
      have htarget := havoids (count + 1) (by omega) (le_refl _)
      have hstep := twoCornerEdge_faceRotation_old_of_avoids
        code hwell first second ((code.faceRotation^[count]) start)
        (by simpa only [Function.iterate_succ_apply'] using htarget.1)
        (by simpa only [Function.iterate_succ_apply'] using htarget.2)
      calc
        (((twoCornerEdgeMapCode code first second).faceRotation)^[count + 1])
            (pendantOldDart code start) =
          (twoCornerEdgeMapCode code first second).faceRotation
            ((((twoCornerEdgeMapCode code first second).faceRotation)^[count])
              (pendantOldDart code start)) := by
              exact Function.iterate_succ_apply' _ _ _
        _ = _ := by rw [hprev, hstep, Function.iterate_succ_apply']

/-- The protected old endpoints still share a face after inserting
the edge. The proof records the exact surviving walk, so it can be
used again by a later insertion. -/
theorem twoCornerEdge_sameFace_old_of_avoids
    (code : MapCode) (hwell : code.WellFormed)
    (first second start finish : Fin code.dartCount) (count : ℕ)
    (hwalk : (code.faceRotation^[count]) start = finish)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (code.faceRotation^[step]) start ≠ code.rotation first ∧
      (code.faceRotation^[step]) start ≠ code.rotation second) :
    ((twoCornerEdgeMapCode code first second).facePermutation
      (twoCornerEdgeMapCode_wellFormed code hwell first second)).SameCycle
        (pendantOldDart code start) (pendantOldDart code finish) := by
  have hsurvive := twoCornerEdge_faceRotation_iterate_old_of_avoids
    code hwell first second start count havoids
  rw [hwalk] at hsurvive
  exact (twoCornerEdgeMapCode code first second).sameFace_of_faceRotation_iterate
    (twoCornerEdgeMapCode_wellFormed code hwell first second)
    count _ _ hsurvive

end Undec.Core.Holant.Problem
