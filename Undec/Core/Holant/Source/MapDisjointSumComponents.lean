module

public import Undec.Core.Holant.Source.MapDisjointSum

/-!
# Components of the numbered disjoint map sum

The standard `Fin (n + m) ≃ Fin n ⊕ Fin m` transport identifies the map
component system with the sum of its two input component systems.  This
retains the exact separation of the two tagged dart intervals, including
when both input maps are individually connected.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- The numbered disjoint sum is an isomorphic presentation of the
neutral sum of the two old two-permutation component systems. -/
noncomputable def disjointSumComponentIsomorphism
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    PermutationSystem.Isomorphism
      ((left.disjointSum right).componentPermutationSystem
        (left.disjointSum_wellFormed right hleft hright))
      (PermutationSystem.sum
        (left.componentPermutationSystem hleft)
        (right.componentPermutationSystem hright)) where
  pointEquiv := finSumFinEquiv.symm
  left_commutes := by
    intro dart
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point with
    | inl old =>
        change finSumFinEquiv.symm
            (((left.disjointSum right).rotationPermutation
              (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inl old))) =
          (Equiv.Perm.sumCongr (left.rotationPermutation hleft)
            (right.rotationPermutation hright))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl old)))
        simpa only [Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inl,
          rotationPermutation_apply] using
          congrArg finSumFinEquiv.symm
            (left.disjointSum_rotationPermutation_left
              right hleft hright old)
    | inr old =>
        change finSumFinEquiv.symm
            (((left.disjointSum right).rotationPermutation
              (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inr old))) =
          (Equiv.Perm.sumCongr (left.rotationPermutation hleft)
            (right.rotationPermutation hright))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr old)))
        simpa only [Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inr,
          rotationPermutation_apply] using
          congrArg finSumFinEquiv.symm
            (left.disjointSum_rotationPermutation_right
              right hleft hright old)
  right_commutes := by
    intro dart
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point with
    | inl old =>
        change finSumFinEquiv.symm
            (((left.disjointSum right).pairingPermutation
              (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inl old))) =
          (Equiv.Perm.sumCongr (left.pairingPermutation hleft)
            (right.pairingPermutation hright))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl old)))
        simpa only [Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inl,
          pairingPermutation_apply] using
          congrArg finSumFinEquiv.symm
            (left.disjointSum_pairingPermutation_left
              right hleft hright old)
    | inr old =>
        change finSumFinEquiv.symm
            (((left.disjointSum right).pairingPermutation
              (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inr old))) =
          (Equiv.Perm.sumCongr (left.pairingPermutation hleft)
            (right.pairingPermutation hright))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr old)))
        simpa only [Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inr,
          pairingPermutation_apply] using
          congrArg finSumFinEquiv.symm
            (left.disjointSum_pairingPermutation_right
              right hleft hright old)

/-- Connectivity in a numbered disjoint sum is exactly connectivity
inside one tagged summand. -/
theorem disjointSum_connected_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (source target : Fin (left.dartCount + right.dartCount)) :
    ((left.disjointSum right).componentPermutationSystem
      (left.disjointSum_wellFormed right hleft hright)).Connected
        source target ↔
      PermutationSystem.SumConnectedRel
        (left.componentPermutationSystem hleft)
        (right.componentPermutationSystem hright)
        (finSumFinEquiv.symm source)
        (finSumFinEquiv.symm target) := by
  exact ((left.disjointSumComponentIsomorphism right hleft hright).connected_iff
    source target).trans (PermutationSystem.sum_connected_iff _ _ _ _)

/-- Disjoint map components add, with no hidden gluing at the interval
boundary. -/
theorem disjointSum_componentCount
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).componentCount =
      left.componentCount + right.componentCount := by
  rw [← (left.disjointSum right).componentPermutationSystem_componentCount
    (left.disjointSum_wellFormed right hleft hright),
    ← left.componentPermutationSystem_componentCount hleft,
    ← right.componentPermutationSystem_componentCount hright,
    (left.disjointSumComponentIsomorphism right hleft hright).componentCount_eq]
  exact PermutationSystem.componentCount_sum _ _

end MapCode

end Undec.Core.Holant.Source
