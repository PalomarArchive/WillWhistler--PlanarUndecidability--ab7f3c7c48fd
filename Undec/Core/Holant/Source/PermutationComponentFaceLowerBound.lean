module

public import Undec.Core.Holant.Source.GeneratedComponentProductOrbit

/-!
# Every generated component has a product-permutation orbit

The orbit of `left * right` containing any representative lies inside
one generated component. Choosing one representative per component
injects the component quotient into the product-orbit quotient.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Undec.Core.Holant.Source.Permutation
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def componentToProductOrbit
    (system : PermutationSystem α) :
    system.ComponentQuotient → OrbitQuotient (system.left * system.right) :=
  fun component => Quotient.mk _ (Quotient.out component)

omit [DecidableEq α] in
theorem componentToProductOrbit_injective
    (system : PermutationSystem α) :
    Function.Injective (componentToProductOrbit system) := by
  intro first second heq
  have hsame : (system.left * system.right).SameCycle
      (Quotient.out first) (Quotient.out second) := Quotient.exact heq
  have hconnected := system.connected_of_mul_sameCycle hsame
  calc
    first = (Quotient.mk _ (Quotient.out first) : system.ComponentQuotient) :=
      (Quotient.out_eq first).symm
    _ = Quotient.mk _ (Quotient.out second) := Quotient.sound hconnected
    _ = second := Quotient.out_eq second

/-- The number of generated components never exceeds the number of
cycles of the product permutation. In a map these are face cycles. -/
theorem componentCount_le_productOrbitCount
    (system : PermutationSystem α) :
    system.componentCount ≤ orbitCount (system.left * system.right) := by
  rw [← card_orbitQuotient]
  exact Nat.card_le_card_of_injective
    (componentToProductOrbit system)
      (componentToProductOrbit_injective system)

end Undec.Core.Holant.Source.PermutationSystem
