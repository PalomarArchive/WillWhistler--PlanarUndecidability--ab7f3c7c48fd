module

public import Undec.Core.Holant.Source.GeneratedComponentTrace
public import Undec.Core.Holant.Source.MapComponentQuotient

/-!
# Map components as two-permutation generated components

This module is the narrow adapter between the neutral
`PermutationSystem` component kernel and a well-formed `MapCode`.  It
packages the map's vertex rotation and edge pairing as the two generators,
identifies their step relations, transports the component quotient, and
proves equality with the existing executable map component count.

No diagram substitution, face surgery, Euler-characteristic, genus, or
planarity theorem is imported or stated here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- The two proof-side permutations that generate the components of a
well-formed combinatorial map. -/
noncomputable def componentPermutationSystem
    (code : MapCode) (hwellFormed : code.WellFormed) :
    PermutationSystem (Fin code.dartCount) where
  left := code.rotationPermutation hwellFormed
  right := code.pairingPermutation hwellFormed

/-- The neutral two-permutation step is literally the map component step. -/
theorem componentPermutationSystem_step_iff
    (code : MapCode) (hwellFormed : code.WellFormed)
    (source target : Fin code.dartCount) :
    (code.componentPermutationSystem
        hwellFormed).Step source target ↔
      code.ComponentStep source target :=
  Iff.rfl

/-- The neutral and map-specific component quotients are canonically
equivalent by the identity on darts. -/
noncomputable def componentPermutationSystemQuotientEquiv
    (code : MapCode) (hwellFormed : code.WellFormed) :
    (code.componentPermutationSystem
        hwellFormed).ComponentQuotient ≃
      code.ComponentQuotient :=
  Quotient.congr
    (Equiv.refl (Fin code.dartCount))
    (fun _ _ => Iff.rfl)

/-- The neutral proof-side count of the map's two generators is exactly
the existing executable map component count. -/
theorem componentPermutationSystem_componentCount
    (code : MapCode) (hwellFormed : code.WellFormed) :
    (code.componentPermutationSystem
        hwellFormed).componentCount =
      code.componentCount := by
  unfold PermutationSystem.componentCount
  rw [Nat.card_congr
    (componentPermutationSystemQuotientEquiv
      code hwellFormed)]
  exact
    (code.componentCount_eq_natCard_componentQuotient
      hwellFormed).symm

end Undec.Core.Holant.Source.MapCode
