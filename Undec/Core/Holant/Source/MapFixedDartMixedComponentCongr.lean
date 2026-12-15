module

public import Undec.Core.Holant.Source.MapFixedDartComponentCongr

/-!
# Mixed fixed/rotation connectivity under equality of numbered maps
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem notConnected_fixed_rotation_of_eq
    {n : ℕ} (first second : FixedDartMap n)
    (heq : first = second)
    (hfirst : first.val.WellFormed)
    (hsecond : second.val.WellFormed)
    (left site : Fin n)
    (hnot : ¬(first.val.componentPermutationSystem hfirst).Connected
      (Fin.cast first.property.symm left)
      (first.val.rotation (Fin.cast first.property.symm site))) :
    ¬(second.val.componentPermutationSystem hsecond).Connected
      (Fin.cast second.property.symm left)
      (second.val.rotation (Fin.cast second.property.symm site)) := by
  cases heq
  exact hnot

end Undec.Core.Holant.Source.FixedDartMap
