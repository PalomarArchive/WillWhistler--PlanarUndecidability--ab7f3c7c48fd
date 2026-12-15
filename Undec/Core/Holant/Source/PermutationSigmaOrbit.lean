module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Orbits of fibrewise permutations

`Equiv.sigmaCongrRight` acts independently in every dependent fibre.  This
module records the two orbit facts needed by canonical shape rotations:

* integer powers continue to act fibrewise;
* points in one fibre inherit every orbit relation from that fibre, while
  points in one total-space orbit have the same base index.

It also records that finite rotation and its inverse are transitive on every
inhabited `Fin` carrier.  There is no diagram, map, component, Euler, genus,
or substitution dependency.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- Integer powers of a fibrewise permutation remain fibrewise, with the
same power taken in every fibre. -/
theorem sigmaCongrRight_zpow
    {index : Type*}
    {fiber : index → Type*}
    (family :
      ∀ position,
        Equiv.Perm (fiber position))
    (power : ℤ) :
    (Equiv.Perm.sigmaCongrRight
      family) ^ power =
      Equiv.Perm.sigmaCongrRight
        (fun position =>
          (family position) ^ power) := by
  calc
    (Equiv.Perm.sigmaCongrRight
        family) ^ power =
        Equiv.Perm.sigmaCongrRight
          (family ^ power) := by
      simpa only [
        Equiv.Perm.sigmaCongrRightHom_apply
      ] using
        ((Equiv.Perm.sigmaCongrRightHom
          fiber).map_zpow family power).symm
    _ =
        Equiv.Perm.sigmaCongrRight
          (fun position =>
            (family position) ^ power) := by
      rfl

/-- A same-cycle witness inside one fibre lifts to the dependent
fibrewise permutation. -/
theorem sameCycle_sigmaCongrRight_of_sameFiber
    {index : Type*}
    {fiber : index → Type*}
    (family :
      ∀ position,
        Equiv.Perm (fiber position))
    (position : index)
    (first second : fiber position)
    (hsame :
      (family position).SameCycle
        first second) :
    (Equiv.Perm.sigmaCongrRight
      family).SameCycle
        ⟨position, first⟩
        ⟨position, second⟩ := by
  rcases hsame with
    ⟨power, hpower⟩
  refine ⟨power, ?_⟩
  rw [sigmaCongrRight_zpow]
  exact
    congrArg
      (Sigma.mk position)
      hpower

/-- One orbit of a fibrewise permutation never crosses base indices. -/
theorem sigmaCongrRight_fst_eq_of_sameCycle
    {index : Type*}
    {fiber : index → Type*}
    (family :
      ∀ position,
        Equiv.Perm (fiber position))
    (first second : Sigma fiber)
    (hsame :
      (Equiv.Perm.sigmaCongrRight
        family).SameCycle
          first second) :
    first.1 = second.1 := by
  rcases hsame with
    ⟨power, hpower⟩
  rw [sigmaCongrRight_zpow] at hpower
  simpa using
    congrArg Sigma.fst hpower

/-- Finite rotation is transitive on every `Fin count` carrier.  The empty
case is vacuous and the singleton case is reflexive. -/
theorem finRotate_sameCycle
    {count : ℕ}
    (first second : Fin count) :
    (finRotate count).SameCycle
      first second := by
  cases count with
  | zero =>
      exact Fin.elim0 first
  | succ count =>
      cases count with
      | zero =>
          have hfirst :
              first = 0 :=
            Fin.eq_zero first
          have hsecond :
              second = 0 :=
            Fin.eq_zero second
          subst first
          subst second
          exact
            Equiv.Perm.SameCycle.refl
              (finRotate 1) 0
      | succ count =>
          exact
            isCycle_finRotate.sameCycle
              (Equiv.Perm.mem_support.mp
                (by simp))
              (Equiv.Perm.mem_support.mp
                (by simp))

/-- Cyclic predecessor, the inverse finite rotation used by canonical
shape codes, is transitive on the same carrier. -/
theorem finRotate_symm_sameCycle
    {count : ℕ}
    (first second : Fin count) :
    ((finRotate count)⁻¹).SameCycle
      first second := by
  simpa using
    (finRotate_sameCycle
      first second).inv

end Undec.Core.Holant.Source.Permutation
