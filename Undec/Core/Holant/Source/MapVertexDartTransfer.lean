module

public import Undec.Core.Holant.Source.MapVertexCornerJoinSameFacePlanar
public import Undec.Core.Holant.Source.MapVertexCornerJoinDifferentComponents
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Move one incidence dart between variable vertices

An occurrence reassignment changes the vertex rotation, never the
edge pairing. Given the predecessor of a selected dart, one target
swap makes that dart a singleton vertex. A second target swap joins
the singleton into another vertex cycle. This is the map operation
needed for the two old clause occurrences in a crossover splice.

The first split preserves planarity by the same-cycle Euler-potential
inequality. The second join is planar under either a same-face or a
cross-component corner certificate. A later strip construction must
provide those corridor certificates at its chosen occurrence sites.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A target swap within one vertex cycle preserves planarity. The
component-Euler measure can only decrease, and is nonnegative for a
well-formed map. -/
theorem joinVertexCorners_isPlanar_of_sameVertex
    (code : MapCode) (hplane : code.IsPlanar)
    (first second : Fin code.dartCount)
    (hsame : (code.rotationPermutation hplane.1).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).IsPlanar := by
  let joined := code.joinVertexCorners first second
  have hjoined : joined.WellFormed :=
    code.joinVertexCorners_wellFormed hplane.1 first second
  have hbound : joined.componentEulerMeasure ≤ code.componentEulerMeasure := by
    rw [code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hplane.1,
      joined.componentEulerMeasure_eq_eulerPotential_add_edgeCount hjoined,
      code.joinVertexCorners_componentSystem hplane.1 first second]
    change
      ((code.componentPermutationSystem hplane.1).swapLeft
        (code.rotation first) (code.rotation second)).eulerPotential +
          (code.edgeCount : ℤ) ≤
      (code.componentPermutationSystem hplane.1).eulerPotential +
          (code.edgeCount : ℤ)
    simpa only [add_comm] using add_le_add_right
      ((code.componentPermutationSystem hplane.1).eulerPotential_swapLeft_le_of_left_sameCycle
        hsame) (code.edgeCount : ℤ)
  have hzero : code.componentEulerMeasure = 0 :=
    (code.isPlanar_iff_componentEulerMeasure_eq_zero hplane.1).mp hplane
  apply (joined.isPlanar_iff_componentEulerMeasure_eq_zero hjoined).mpr
  have hnonneg := joined.componentEulerMeasure_nonnegative hjoined
  omega

/-- Cut one dart out of its current vertex rotation cycle. The
equation `code.rotation predecessor = selected` identifies the
physical predecessor and is used by the fixed-point theorem below. -/
def detachVertexDart (code : MapCode)
    (predecessor selected : Fin code.dartCount) : MapCode :=
  code.joinVertexCorners predecessor selected

/-- Splitting out one displayed occurrence is always planar. -/
theorem detachVertexDart_isPlanar
    (code : MapCode) (hplane : code.IsPlanar)
    (predecessor selected : Fin code.dartCount)
    (hbefore : code.rotation predecessor = selected) :
    (code.detachVertexDart predecessor selected).IsPlanar := by
  apply code.joinVertexCorners_isPlanar_of_sameVertex hplane
  rw [hbefore]
  exact (Equiv.Perm.sameCycle_apply_right).mpr
    (Equiv.Perm.SameCycle.refl (code.rotationPermutation hplane.1) selected)

/-- Join the detached singleton dart into a target vertex cycle. -/
def transferVertexDart (code : MapCode)
    (predecessor selected target : Fin code.dartCount) : MapCode :=
  (code.detachVertexDart predecessor selected).joinVertexCorners
    selected target

theorem detachVertexDart_wellFormed
    (code : MapCode) (hwell : code.WellFormed)
    (predecessor selected : Fin code.dartCount) :
    (code.detachVertexDart predecessor selected).WellFormed :=
  code.joinVertexCorners_wellFormed hwell predecessor selected

theorem transferVertexDart_wellFormed
    (code : MapCode) (hwell : code.WellFormed)
    (predecessor selected target : Fin code.dartCount) :
    (code.transferVertexDart predecessor selected target).WellFormed :=
  (code.detachVertexDart predecessor selected).joinVertexCorners_wellFormed
    (code.detachVertexDart_wellFormed hwell predecessor selected)
    selected target

@[simp] theorem transferVertexDart_dartCount
    (code : MapCode)
    (predecessor selected target : Fin code.dartCount) :
    (code.transferVertexDart predecessor selected target).dartCount =
      code.dartCount := rfl

@[simp] theorem transferVertexDart_pairing
    (code : MapCode)
    (predecessor selected target dart : Fin code.dartCount) :
    (code.transferVertexDart predecessor selected target).pairing dart =
      code.pairing dart := rfl

/-- The first target swap makes the selected occurrence a singleton
vertex while bypassing it in its old variable rotation. -/
theorem detachVertexDart_fixed
    (code : MapCode)
    (predecessor selected : Fin code.dartCount)
    (hbefore : code.rotation predecessor = selected) :
    (code.detachVertexDart predecessor selected).rotation selected =
      selected := by
  change Equiv.swap (code.rotation predecessor)
      (code.rotation selected) (code.rotation selected) = selected
  rw [hbefore]
  simp

/-- The singleton lies in a distinct vertex orbit from every other
dart; this supplies the distinct-vertex premise for the second join. -/
theorem detachVertexDart_separate_target
    (code : MapCode) (hwell : code.WellFormed)
    (predecessor selected target : Fin code.dartCount)
    (hbefore : code.rotation predecessor = selected)
    (htarget : target ≠ selected) :
    ¬ ((code.detachVertexDart predecessor selected).rotationPermutation
      (code.detachVertexDart_wellFormed hwell predecessor selected)).SameCycle
        selected target := by
  intro hsame
  apply htarget
  exact Permutation.sameCycle_eq_of_fixed hsame
    (by
      change (code.detachVertexDart predecessor selected).rotation selected = selected
      exact code.detachVertexDart_fixed predecessor selected hbefore)

/-- Under a certified planar split, a same-face corridor to the
target variable makes the whole occurrence reassignment planar. -/
theorem transferVertexDart_isPlanar_of_sameFace
    (code : MapCode) (hwell : code.WellFormed)
    (predecessor selected target : Fin code.dartCount)
    (hbefore : code.rotation predecessor = selected)
    (htarget : target ≠ selected)
    (hsplit : (code.detachVertexDart predecessor selected).IsPlanar)
    (hface :
      ((code.detachVertexDart predecessor selected).facePermutation
        hsplit.1).SameCycle
          ((code.detachVertexDart predecessor selected).rotation selected)
          ((code.detachVertexDart predecessor selected).rotation target)) :
    (code.transferVertexDart predecessor selected target).IsPlanar := by
  exact (code.detachVertexDart predecessor selected).joinVertexCorners_isPlanar_of_sameFace
    hsplit selected target
    (code.detachVertexDart_separate_target hwell predecessor selected target
      hbefore htarget) hface

/-- The second join can instead cross two currently distinct graph
components; no same-face premise is then needed. -/
theorem transferVertexDart_isPlanar_of_separateComponents
    (code : MapCode)
    (predecessor selected target : Fin code.dartCount)
    (hsplit : (code.detachVertexDart predecessor selected).IsPlanar)
    (hseparate :
      ¬ ((code.detachVertexDart predecessor selected).componentPermutationSystem
        hsplit.1).Connected
          ((code.detachVertexDart predecessor selected).rotation selected)
          ((code.detachVertexDart predecessor selected).rotation target)) :
    (code.transferVertexDart predecessor selected target).IsPlanar := by
  exact (code.detachVertexDart predecessor selected).joinVertexCorners_isPlanar_of_not_connected
    hsplit selected target hseparate

end Undec.Core.Holant.Source.MapCode
