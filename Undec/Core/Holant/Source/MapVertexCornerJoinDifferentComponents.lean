module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.MapEulerSurgery

/-!
# A cross-component vertex join preserves total genus

Joining one rotation corner from each of two different generated
components merges a vertex cycle, a face cycle, and a component.
The resulting map has the same component-Euler measure. This is the
second local move needed to merge boundary leaves into one outer
vertex; the same-face case is already in `MapVertexCornerJoin`.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source

/-- Swapping vertex-rotation targets from different map components
preserves the component-Euler measure exactly. -/
theorem joinVertexCorners_componentEulerMeasure_eq_of_not_connected
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate : ¬ (code.componentPermutationSystem hwell).Connected
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).componentEulerMeasure =
      code.componentEulerMeasure := by
  let joined := code.joinVertexCorners first second
  let hjoined := code.joinVertexCorners_wellFormed hwell first second
  let system := code.componentPermutationSystem hwell
  have hpotential := system.eulerPotential_swapLeft_eq_of_not_connected
    hseparate
  have hnew := joined.componentEulerMeasure_eq_eulerPotential_add_edgeCount hjoined
  have hold := code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell
  rw [code.joinVertexCorners_componentSystem hwell first second] at hnew
  have hedge : joined.edgeCount = code.edgeCount := rfl
  rw [hedge] at hnew
  change ((code.componentPermutationSystem hwell).swapLeft
      (code.rotation first) (code.rotation second)).eulerPotential =
    (code.componentPermutationSystem hwell).eulerPotential at hpotential
  exact hnew.trans ((congrArg (fun x : ℤ => x + (code.edgeCount : ℤ))
    hpotential).trans hold.symm)

/-- A corner join across two distinct components preserves genus zero.
The separated-component premise names the actual swapped targets. -/
theorem joinVertexCorners_isPlanar_of_not_connected
    (code : MapCode) (hplane : code.IsPlanar)
    (first second : Fin code.dartCount)
    (hseparate : ¬ (code.componentPermutationSystem hplane.1).Connected
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).IsPlanar := by
  apply ((code.joinVertexCorners first second).hasTotalGenus_iff_componentEulerMeasure 0).mpr
  refine ⟨code.joinVertexCorners_wellFormed hplane.1 first second, ?_⟩
  rw [code.joinVertexCorners_componentEulerMeasure_eq_of_not_connected
    hplane.1 first second hseparate]
  exact (code.hasTotalGenus_iff_componentEulerMeasure 0).mp hplane |>.2

end Undec.Core.Holant.Source.MapCode
