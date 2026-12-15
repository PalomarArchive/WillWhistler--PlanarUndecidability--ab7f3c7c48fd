module

public import Undec.Core.Holant.Problem.PlanarPottsTwoAnchorFrameJoin
public import Undec.Core.Holant.Problem.PlanarPottsThreeFaceGuardRoute

/-!
# Two frame joins followed by three reference guards

The five operations are physical planar-map operations. The first
two identify the cell anchors with host anchors on certified faces;
the last three connect separate reference-copy vertices to the three
signals with certified same-face edges. This module states the exact
colouring filter on the original numbered map. It does not infer
that arbitrary formula incidences provide the required face sectors.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

structure FramedThreeGuardRoute (input : PlanarPottsInput) where
  anchors : TwoAnchorFrameJoin input
  guards : ThreeFaceGuardRoute anchors.output

namespace FramedThreeGuardRoute

noncomputable def output {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) : PlanarPottsInput :=
  route.guards.output

@[simp] theorem output_dartCount {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) :
    route.output.val.dartCount = input.val.dartCount + 6 := by
  rw [output, ThreeFaceGuardRoute.output_dartCount]
  simp

/-- Exact factor-one law for the five physical operations, stated
on the original numbered dart carrier. -/
theorem count_output {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) :
    planarThreeColouringCount route.output =
      Nat.card {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          old route.anchors.falseJoin.hostPort =
            old route.anchors.falseJoin.cellPort ∧
          old route.anchors.referenceJoin.hostPort =
            old route.anchors.referenceJoin.cellPort ∧
          old route.guards.first.reference ≠
            old route.guards.first.signal ∧
          old route.guards.secondReference ≠
            old route.guards.secondSignal ∧
          old route.guards.thirdReference ≠
            old route.guards.thirdSignal} := by
  rw [show route.output = route.guards.output from rfl,
    route.guards.count_output]
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
    rw [route.anchors.proper_iff colour]
    tauto)

end FramedThreeGuardRoute

end Undec.Core.Holant.Problem
