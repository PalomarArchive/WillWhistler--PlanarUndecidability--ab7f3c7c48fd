module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Count permutation orbits with a complete label

An orbit-invariant label that separates exactly the orbits and attains
every label identifies the orbit quotient with the label type. This
lemma is intended for explicit plane maps whose rotation and face
cycles have simple numeric labels.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

noncomputable def orbitQuotientEquivLabel
    (permutation : Equiv.Perm α) (label : α → β)
    (hcomplete : ∀ first second,
      permutation.SameCycle first second ↔
        label first = label second)
    (hsurjective : Function.Surjective label) :
    OrbitQuotient permutation ≃ β where
  toFun := Quotient.lift label
    (fun first second hsame => (hcomplete first second).mp hsame)
  invFun target := ⟦(hsurjective target).choose⟧
  left_inv orbit := by
    refine Quotient.inductionOn orbit fun point => ?_
    apply Quotient.sound
    apply (hcomplete _ _).2
    exact (hsurjective (label point)).choose_spec
  right_inv target :=
    (hsurjective target).choose_spec

/-- Complete finite orbit labels compute the exact orbit count. -/
theorem orbitCount_eq_natCard_label
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (label : α → β)
    (hcomplete : ∀ first second,
      permutation.SameCycle first second ↔
        label first = label second)
    (hsurjective : Function.Surjective label) :
    orbitCount permutation = Nat.card β := by
  rw [← card_orbitQuotient permutation]
  exact Nat.card_congr
    (orbitQuotientEquivLabel permutation label hcomplete hsurjective)

end Undec.Core.Holant.Source.Permutation
