module

public import Undec.Core.Holant.Source.GeneratedComponentEulerSurgery

/-!
# Euler potential under simultaneous relabelling

This module proves one invariant of the neutral two-permutation kernel:
an isomorphism which relabels both generators preserves its Euler
potential.

The proof records the three transported quantities separately:

* generated-component count;
* left-generator orbit count; and
* orbit count of the left-right product.

This is the narrow adapter needed when a carrier-changing surgery result
is identified with a canonical output system.  There is no map, shape,
substitution, boundary, genus, or planarity statement here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

namespace PermutationSystem.Isomorphism

variable {α β : Type*}
variable {first : PermutationSystem α}
variable {second : PermutationSystem β}

/-- A simultaneous relabelling intertwines the products of the two
generators. -/
theorem product_commutes
    (isomorphism : Isomorphism first second) :
    ∀ point,
      isomorphism.pointEquiv
          ((first.left * first.right) point) =
        (second.left * second.right)
          (isomorphism.pointEquiv point) := by
  intro point
  simp only [Equiv.Perm.mul_apply]
  rw [isomorphism.left_commutes,
    isomorphism.right_commutes]

/-- The neutral Euler potential is invariant under a simultaneous
relabelling of both generators. -/
theorem eulerPotential_eq
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (isomorphism : Isomorphism first second) :
    first.eulerPotential =
      second.eulerPotential := by
  have hcomponent :=
    isomorphism.componentCount_eq
  have hleft :=
    orbitCount_conj_equiv
      isomorphism.pointEquiv
      isomorphism.left_commutes
  have hproduct :=
    orbitCount_conj_equiv
      isomorphism.pointEquiv
      isomorphism.product_commutes
  unfold PermutationSystem.eulerPotential
  rw [hcomponent, hleft, hproduct]

end PermutationSystem.Isomorphism

end Undec.Core.Holant.Source
