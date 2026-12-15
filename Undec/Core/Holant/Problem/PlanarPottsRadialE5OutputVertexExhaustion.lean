module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathClassifier
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathEndpoints
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex

/-!
# Exhaustion of final E5 rotation-orbit vertices

Every canonical output vertex has a representative dart. The numeric
output-dart classifier makes that dart either an old compact dart or
one half of an appended red block. Both block halves have the same
canonical rotation-orbit index.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Every vertex of the official final E5 sorted occurrence graph is
the orbit of an old compact dart or of an appended red-block root. -/
theorem radialE5OutputVertex_old_or_redBlock
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (vertex : Fin (planarPottsCanonicalVertexCount
      (radialSourceE5Input source k hk))) :
    (∃ old : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
      vertex = canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk old)) ∨
    (∃ redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))),
      ∃ step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1),
        vertex = canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5RedBlockRoot source k hk redSite step)) := by
  let output := radialSourceE5Input source k hk
  let rotation := output.val.rotationPermutation output.property.1
  let dart : Fin output.val.dartCount :=
    (canonicalOrbitSeeds rotation).get vertex
  have hvertex : canonicalOrbitIndex rotation dart = vertex :=
    canonicalOrbitIndex_get rotation vertex
  rcases radialE5OutputDart_cases source k hk dart with
    ⟨old, hold⟩ | ⟨redSite, step, hroot | hleaf⟩
  · left
    have hdart : dart = radialE5OldDart source k hk old := by
      apply Fin.ext
      simpa only [radialE5OldDart_val] using hold
    refine ⟨old, ?_⟩
    change vertex = canonicalOrbitIndex rotation
      (radialE5OldDart source k hk old)
    rw [← hdart]
    exact hvertex.symm
  · right
    refine ⟨redSite, step, ?_⟩
    change vertex = canonicalOrbitIndex rotation
      (radialE5RedBlockRoot source k hk redSite step)
    rw [← hroot]
    exact hvertex.symm
  · right
    have horbit : canonicalOrbitIndex rotation dart =
        canonicalOrbitIndex rotation
          (radialE5RedBlockRoot source k hk redSite step) := by
      exact (radialE5RedBlock_orbit_iff
        source k hk redSite step dart).mpr (Or.inr hleaf)
    refine ⟨redSite, step, ?_⟩
    change vertex = canonicalOrbitIndex rotation
      (radialE5RedBlockRoot source k hk redSite step)
    exact hvertex.symm.trans horbit

end Undec.Core.Holant.Problem
