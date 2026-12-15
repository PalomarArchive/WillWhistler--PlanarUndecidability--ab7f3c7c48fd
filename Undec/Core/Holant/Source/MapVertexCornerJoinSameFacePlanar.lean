module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.MapEulerBound

/-!
# Same-face corner joins in a possibly disconnected plane map

`MapVertexCornerJoin.joinVertexCorners_isPlane` is stated for a connected
map. A boundary-leaf forest can have many components, so the same local
move needs a componentwise planarity statement. The two corners must be
in different vertex cycles and on the same face cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source

theorem joinVertexCorners_componentCount_eq_of_sameFace
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate : ¬ (code.rotationPermutation hwell).SameCycle first second)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).componentCount =
      code.componentCount := by
  let system := code.componentPermutationSystem hwell
  have hfirst : system.left.SameCycle first (system.left first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecond : system.left.SameCycle second (system.left second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hnext : ¬ system.left.SameCycle
      (system.left first) (system.left second) := by
    intro h
    exact hseparate ((hfirst.trans h).trans hsecond.symm)
  have hold : system.Connected (system.left first) (system.left second) := by
    apply system.connected_of_mul_sameCycle
    change (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)
    exact hsame
  have hnew : (system.swapLeft (system.left first) (system.left second)).Connected
      (system.left first) (system.left second) :=
    (system.swapLeft (system.left first) (system.left second))
      |>.connected_of_left_sameCycle
        (Undec.Core.Holant.Source.Permutation.sameCycle_swap_mul_of_not_sameCycle
          hnext)
  have hcount := system.componentCount_swapLeft_eq_of_connected hold hnew
  have hsystem :
      (code.joinVertexCorners first second).componentPermutationSystem
        (code.joinVertexCorners_wellFormed hwell first second) =
      system.swapLeft (system.left first) (system.left second) := by
    simpa only [system, componentPermutationSystem, rotationPermutation_apply] using
      code.joinVertexCorners_componentSystem hwell first second
  have hjoinedCount :=
    (code.joinVertexCorners first second).componentPermutationSystem_componentCount
      (code.joinVertexCorners_wellFormed hwell first second)
  rw [hsystem] at hjoinedCount
  have holdCount := code.componentPermutationSystem_componentCount hwell
  change system.componentCount = code.componentCount at holdCount
  exact hjoinedCount.symm.trans (hcount.trans holdCount)

theorem joinVertexCorners_isPlanar_of_sameFace
    (code : MapCode) (hplane : code.IsPlanar)
    (first second : Fin code.dartCount)
    (hseparate : ¬ (code.rotationPermutation hplane.1).SameCycle first second)
    (hsame : (code.facePermutation hplane.1).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).IsPlanar := by
  apply ((code.joinVertexCorners first second).hasTotalGenus_iff_componentEulerMeasure 0).mpr
  refine ⟨code.joinVertexCorners_wellFormed hplane.1 first second, ?_⟩
  have hmeasure := code.joinVertexCorners_eulerCharacteristic
    hplane.1 first second hseparate hsame
  have hcount := code.joinVertexCorners_componentCount_eq_of_sameFace
    hplane.1 first second hseparate hsame
  have hzero := (code.hasTotalGenus_iff_componentEulerMeasure 0).mp hplane |>.2
  unfold componentEulerMeasure at hzero ⊢
  rw [hcount, hmeasure]
  exact hzero

end Undec.Core.Holant.Source.MapCode
