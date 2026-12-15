module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinInterval

/-!
# Component tests under equality of fixed-carrier maps

This small transport avoids rewriting inside the proof-dependent
permutation-system constructor when two fold expressions are equal.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem notConnected_rotation_of_eq
    {n : ℕ} (first second : FixedDartMap n)
    (heq : first = second)
    (hfirst : first.val.WellFormed)
    (hsecond : second.val.WellFormed)
    (site : Fin n × Fin n)
    (hnot : ¬(first.val.componentPermutationSystem hfirst).Connected
      (first.val.rotation (Fin.cast first.property.symm site.1))
      (first.val.rotation (Fin.cast first.property.symm site.2))) :
    ¬(second.val.componentPermutationSystem hsecond).Connected
      (second.val.rotation (Fin.cast second.property.symm site.1))
      (second.val.rotation (Fin.cast second.property.symm site.2)) := by
  cases heq
  exact hnot

end Undec.Core.Holant.Source.FixedDartMap
