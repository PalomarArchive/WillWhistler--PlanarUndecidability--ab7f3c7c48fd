module

public import Undec.Core.Holant.Source.MapVertexCornerJoinSameFacePlanar
public import Undec.Core.Holant.Source.MapVertexCornerJoinDifferentComponents

/-! # Finite certified corner-join traces -/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- One physical corner identification certified either across old map
components or between distinct vertices of a single old face. -/
def CertifiedPlanarCornerJoin (before after : MapCode) : Prop :=
  ∃ first second : Fin before.dartCount,
    after = before.joinVertexCorners first second ∧
      ∃ hwell : before.WellFormed,
        (¬ (before.componentPermutationSystem hwell).Connected
          (before.rotation first) (before.rotation second)) ∨
        (¬ (before.rotationPermutation hwell).SameCycle first second ∧
          (before.facePermutation hwell).SameCycle
            (before.rotation first) (before.rotation second))

/-- A certified local corner join preserves componentwise planarity. -/
theorem isPlanar_of_certifiedPlanarCornerJoin
    {before after : MapCode}
    (hplane : before.IsPlanar)
    (hjoin : CertifiedPlanarCornerJoin before after) :
    after.IsPlanar := by
  obtain ⟨first, second, rfl, hwell, hcase⟩ := hjoin
  rcases hcase with hseparate | ⟨hvertex, hface⟩
  · exact before.joinVertexCorners_isPlanar_of_not_connected
      hplane first second (by simpa using hseparate)
  · exact before.joinVertexCorners_isPlanar_of_sameFace
      hplane first second (by simpa using hvertex) (by simpa using hface)

/-- A finite sequence of certified physical corner joins remains planar.
The endpoint equality with a particular target rotation system is a
separate, explicit reconstruction obligation. -/
theorem isPlanar_of_certifiedPlanarCornerJoinTrace
    {before after : MapCode}
    (hplane : before.IsPlanar)
    (htrace : Relation.ReflTransGen CertifiedPlanarCornerJoin before after) :
    after.IsPlanar := by
  induction htrace with
  | refl => exact hplane
  | tail _ hjoin ih =>
      exact isPlanar_of_certifiedPlanarCornerJoin ih hjoin

end Undec.Core.Holant.Source.MapCode
