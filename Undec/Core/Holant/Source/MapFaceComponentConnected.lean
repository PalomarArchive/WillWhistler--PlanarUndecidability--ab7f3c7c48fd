module

public import Undec.Core.Holant.Source.MapEulerBound
public import Undec.Core.Holant.Source.GeneratedComponents

/-!
# Face cycles lie inside generated graph components

One face step traverses one paired edge and then one vertex-rotation
step. Thus a complete face orbit cannot leave its graph component.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

theorem componentConnected_of_faceSameCycle
    (code : MapCode) (hwell : code.WellFormed)
    (left right : Fin code.dartCount)
    (hface : (code.facePermutation hwell).SameCycle left right) :
    (code.componentPermutationSystem hwell).Connected left right := by
  let system := code.componentPermutationSystem hwell
  let face := code.facePermutation hwell
  have hstep (source target : Fin code.dartCount)
      (hmove : OrbitStep face source target) :
      system.Connected source target := by
    change face source = target at hmove
    subst target
    have hpair : system.Connected source (code.pairing source) :=
      system.connected_of_right_sameCycle
        ((Equiv.Perm.sameCycle_apply_right).mpr
          (Equiv.Perm.SameCycle.refl system.right source))
    have hrotation :
        system.Connected (code.pairing source)
          (code.rotation (code.pairing source)) :=
      system.connected_of_left_sameCycle
        ((Equiv.Perm.sameCycle_apply_right).mpr
          (Equiv.Perm.SameCycle.refl system.left
            (code.pairing source)))
    change system.Connected source
      (code.rotation (code.pairing source))
    exact Relation.EqvGen.trans _ _ _ hpair hrotation
  have hpath : Relation.EqvGen (OrbitStep face) left right :=
    (eqvGen_orbitStep_iff_sameCycle face left right).2 hface
  exact eqvGen_map_of_rel id hstep hpath

end Undec.Core.Holant.Source.MapCode
