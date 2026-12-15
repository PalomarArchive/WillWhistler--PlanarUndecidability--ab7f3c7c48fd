module

public import Mathlib.GroupTheory.Perm.ConjAct
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Proof-side orbit counts for finite permutations

The executable source checker counts orbits by bounded iteration on numeric
tables.  Surgery arguments are clearer at the permutation level, where
nontrivial cycles and fixed points can be manipulated independently.  This
module defines that proof-side orbit count and proves its basic relabelling
and inversion invariances.

The bridge to
`MapCode.countOrbits` is kept in `Undec.Core.Holant.Source.OrbitCountBridge`.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total number of permutation orbits: nontrivial cycles plus fixed
points. -/
def orbitCount (permutation : Equiv.Perm α) : ℕ :=
  permutation.cycleType.card +
    Fintype.card {point // permutation point = point}

/-- The proof-side orbit count can equivalently be read from the finite set
of nontrivial cycle factors and the fixed-point subtype. -/
theorem orbitCount_eq_card_cycleFactorsFinset_add
    (permutation : Equiv.Perm α) :
    orbitCount permutation =
      permutation.cycleFactorsFinset.card +
        Fintype.card {point // permutation point = point} := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_def, Multiset.card_map]
  rfl

/-- Relabelling a finite permutation by conjugation preserves its number of
orbits. -/
theorem orbitCount_conj
    (permutation relabelling : Equiv.Perm α) :
    orbitCount (relabelling * permutation * relabelling⁻¹) =
      orbitCount permutation := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_conj]
  congr 1
  refine Fintype.card_congr
    (Equiv.subtypeEquiv relabelling.symm fun point => ?_)
  constructor
  · intro hfixed
    have h := congrArg relabelling.symm hfixed
    simpa [Equiv.Perm.mul_apply] using h
  · intro hfixed
    have h := congrArg relabelling hfixed
    simpa [Equiv.Perm.mul_apply] using h

/-- Reversing every cycle preserves the number of permutation orbits. -/
theorem orbitCount_inv (permutation : Equiv.Perm α) :
    orbitCount permutation⁻¹ = orbitCount permutation := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_inv]
  congr 1
  refine Fintype.card_congr
    ((Equiv.refl α).subtypeEquiv fun point => ?_)
  simp only [Equiv.refl_apply]
  constructor
  · intro hfixed
    conv_lhs => rw [← hfixed]
    simp
  · intro hfixed
    conv_lhs => rw [← hfixed]
    simp

/-- The identity has one orbit for each point. -/
theorem orbitCount_one :
    orbitCount (1 : Equiv.Perm α) = Fintype.card α := by
  unfold orbitCount
  simp [Equiv.Perm.cycleType_one]

end Undec.Core.Holant.Source.Permutation
