module

public import Undec.Core.Holant.Source.MapFixedDartMixedComponentCongr

/-!
# Fixed-dart component tests under equality of numbered maps
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem notConnected_fixed_of_eq
    {n : ℕ} (first second : FixedDartMap n)
    (heq : first = second)
    (hfirst : first.val.WellFormed)
    (hsecond : second.val.WellFormed)
    (left right : Fin n)
    (hnot : ¬(first.val.componentPermutationSystem hfirst).Connected
      (Fin.cast first.property.symm left)
      (Fin.cast first.property.symm right)) :
    ¬(second.val.componentPermutationSystem hsecond).Connected
      (Fin.cast second.property.symm left)
      (Fin.cast second.property.symm right) := by
  cases heq
  exact hnot

end Undec.Core.Holant.Source.FixedDartMap
