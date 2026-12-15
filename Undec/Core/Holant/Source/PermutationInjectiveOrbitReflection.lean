module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Orbit reflection along an injective permutation map

An injective map commuting with two permutations reflects orbit
equivalence. Finiteness of the target turns an integer-power orbit
witness into a natural-power witness, which can be pulled back by
injectivity.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- An injective map that commutes with permutations reflects
`SameCycle` between points in its image. -/
theorem sameCycle_reflect_of_injective_semiconj
    {α β : Type*} [Finite β]
    (source : Equiv.Perm α) (target : Equiv.Perm β)
    (embed : α → β)
    (hinjective : Function.Injective embed)
    (hcommute : ∀ point, embed (source point) = target (embed point))
    {first second : α}
    (hsame : target.SameCycle (embed first) (embed second)) :
    source.SameCycle first second := by
  obtain ⟨steps, hsteps⟩ := hsame.exists_nat_pow_eq
  have hpow : ∀ (steps : ℕ) (point : α),
      embed ((source ^ steps) point) =
        (target ^ steps) (embed point) := by
    intro steps
    induction steps with
    | zero =>
        intro point
        simp
    | succ steps ih =>
        intro point
        calc
          embed ((source ^ (steps + 1)) point) =
              embed ((source ^ steps) (source point)) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
          _ = (target ^ steps) (embed (source point)) := ih _
          _ = (target ^ steps) (target (embed point)) := by
                rw [hcommute]
          _ = (target ^ (steps + 1)) (embed point) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
  have hpreimage : (source ^ steps) first = second :=
    hinjective ((hpow steps first).trans hsteps)
  exact ⟨(steps : ℤ), by simpa only [zpow_natCast] using hpreimage⟩

end Undec.Core.Holant.Source.Permutation
