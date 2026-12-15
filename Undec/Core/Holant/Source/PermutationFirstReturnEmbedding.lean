module

public import Undec.Core.Holant.Source.PermutationMarkedOrbitReflect
public import Undec.Core.Holant.Source.PermutationOrbitRestriction

/-!
# First returns through an indexed set of marked points

An injective map `embed : β → α` marks some points of a finite
permutation `ambient`. If `returnPerm` gives the first marked point
reached after a positive number of ambient steps, then the marked
points have the same cycle relation in the two permutations.

This form is convenient when the marked darts have a smaller indexed
carrier, such as the blue darts of a cubic plane map. It complements
`FirstReturnOnMarked`, whose return permutation lives on the ambient
carrier itself.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- `returnPerm` records the first return of each indexed marked
point to the image of `embed`. -/
def FirstReturnOnEmbedding
    {α β : Type*} (ambient : Equiv.Perm α)
    (returnPerm : Equiv.Perm β) (embed : β → α) : Prop :=
  ∀ point : β, ∃ length : ℕ,
    0 < length ∧
    (ambient ^ length) (embed point) =
      embed (returnPerm point) ∧
    ∀ step : ℕ, 0 < step → step < length →
      ∀ other : β,
        (ambient ^ step) (embed point) ≠ embed other

private theorem firstReturnEmbedding_pow_of_ambient
    {α β : Type*} (ambient : Equiv.Perm α)
    (returnPerm : Equiv.Perm β) (embed : β → α)
    (hinj : Function.Injective embed)
    (hreturn : FirstReturnOnEmbedding ambient returnPerm embed)
    (first second : β) (count : ℕ)
    (hcount : (ambient ^ count) (embed first) = embed second) :
    ∃ steps : ℕ, (returnPerm ^ steps) first = second := by
  induction count using Nat.strong_induction_on generalizing first with
  | h count ih =>
      by_cases hzero : count = 0
      · subst count
        exact ⟨0, hinj (by simpa using hcount)⟩
      obtain ⟨length, hpositive, hfinish, havoid⟩ := hreturn first
      have hle : length ≤ count := by
        by_contra hnot
        have hshort : count < length := by omega
        have hnonzero : 0 < count := by omega
        exact havoid count hnonzero hshort second hcount
      have htail :
          (ambient ^ (count - length))
            (embed (returnPerm first)) = embed second := by
        calc
          _ = (ambient ^ (count - length))
              ((ambient ^ length) (embed first)) := by rw [hfinish]
          _ = (ambient ^ count) (embed first) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add,
              Nat.sub_add_cancel hle]
          _ = embed second := hcount
      obtain ⟨steps, hsteps⟩ := ih (count - length)
        (by omega) (returnPerm first) htail
      refine ⟨steps + 1, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact hsteps

/-- On indexed marked points, ambient face cycles and first-return
cycles coincide. -/
theorem FirstReturnOnEmbedding.sameCycle_iff
    {α β : Type*} [Finite α] [Finite β]
    (ambient : Equiv.Perm α) (returnPerm : Equiv.Perm β)
    (embed : β → α) (hinj : Function.Injective embed)
    (hreturn : FirstReturnOnEmbedding ambient returnPerm embed)
    (first second : β) :
    ambient.SameCycle (embed first) (embed second) ↔
      returnPerm.SameCycle first second := by
  constructor
  · intro hsame
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    obtain ⟨steps, hsteps⟩ :=
      firstReturnEmbedding_pow_of_ambient ambient returnPerm
        embed hinj hreturn first second count hcount
    exact ⟨(steps : ℤ), by simpa only [zpow_natCast] using hsteps⟩
  · intro hsame
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    have hlocal (point : β) :
        ambient.SameCycle (embed point)
          (embed (returnPerm point)) := by
      obtain ⟨length, _, hfinish, _⟩ := hreturn point
      have hpow := (Equiv.Perm.sameCycle_pow_right
        (f := ambient) (x := embed point)
        (y := embed point) (n := length)).mpr
          (Equiv.Perm.SameCycle.refl _ _)
      rwa [hfinish] at hpow
    have hiter : ∀ steps : ℕ,
        ambient.SameCycle (embed first)
          (embed ((returnPerm ^ steps) first)) := by
      intro steps
      induction steps with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ steps ih =>
          have hstep := hlocal ((returnPerm ^ steps) first)
          simpa only [pow_succ', Equiv.Perm.mul_apply] using
            ih.trans hstep
    simpa only [hcount] using hiter count

/-- If every selected ambient orbit meets the embedded marked set,
the first-return orbits are exactly those selected ambient orbits. -/
noncomputable def FirstReturnOnEmbedding.orbitQuotientEquivSelected
    {α β : Type*} [Finite α] [Finite β]
    (ambient : Equiv.Perm α) (returnPerm : Equiv.Perm β)
    (embed : β → α) (hinj : Function.Injective embed)
    (hreturn : FirstReturnOnEmbedding ambient returnPerm embed)
    (selected : α → Prop)
    (hconstant : ∀ first second,
      ambient.SameCycle first second →
        (selected first ↔ selected second))
    (hmarked : ∀ point, selected (embed point))
    (hcover : ∀ point, selected point →
      ∃ mark, ambient.SameCycle point (embed mark)) :
    OrbitQuotient returnPerm ≃
      {orbit : OrbitQuotient ambient //
        orbitProperty ambient selected hconstant orbit} := by
  classical
  let map : OrbitQuotient returnPerm →
      {orbit : OrbitQuotient ambient //
        orbitProperty ambient selected hconstant orbit} :=
    Quotient.lift
      (fun point : β =>
        ⟨(⟦embed point⟧ : OrbitQuotient ambient),
          hmarked point⟩)
      (by
        intro first second hsame
        apply Subtype.ext
        exact Quotient.sound
          ((hreturn.sameCycle_iff ambient returnPerm
            embed hinj first second).mpr hsame))
  apply Equiv.ofBijective map
  constructor
  · intro first second heq
    revert heq
    refine Quotient.inductionOn₂ first second ?_
    intro left right heq
    apply Quotient.sound
    have hambient : ambient.SameCycle (embed left) (embed right) :=
      Quotient.exact (congrArg Subtype.val heq)
    exact (hreturn.sameCycle_iff ambient returnPerm
      embed hinj left right).mp hambient
  · rintro ⟨orbit, horbit⟩
    let point := Quotient.out orbit
    have hpoint : selected point := by
      have h := horbit
      rw [← Quotient.out_eq orbit] at h
      exact h
    obtain ⟨mark, hmark⟩ := hcover point hpoint
    refine ⟨⟦mark⟧, ?_⟩
    apply Subtype.ext
    change (⟦embed mark⟧ : OrbitQuotient ambient) = orbit
    rw [← Quotient.out_eq orbit]
    exact Quotient.sound hmark.symm

end Undec.Core.Holant.Source.Permutation
