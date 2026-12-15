module

public import Undec.Core.Holant.Source.PermutationOrbits
public import Mathlib.Data.Fintype.Quotient

/-!
# Permutation orbits as finite quotients

Cycle-factor arithmetic is convenient when a surgery stays on one dart
type.  Source transformations also compress, split, and join dart types.
For those proofs the invariant interface is the quotient by
`Equiv.Perm.SameCycle`.

This module identifies the quotient cardinality with
`Permutation.orbitCount` and proves that an intertwining equivalence
preserves orbit count. This transport applies to flag compression and
face splicing.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- The set of orbits of a permutation, represented as the quotient by
`SameCycle`. -/
abbrev OrbitQuotient (permutation : Equiv.Perm α) :=
  Quotient (Equiv.Perm.SameCycle.setoid permutation)

/-- If one point of an orbit is fixed, the orbit is its singleton. -/
theorem sameCycle_eq_of_fixed
    {permutation : Equiv.Perm α} {first second : α}
    (hsame : permutation.SameCycle first second)
    (hfixed : permutation first = first) :
    second = first := by
  obtain ⟨power, hpower⟩ := hsame
  have hiterate :
      (permutation ^ power) first = first :=
    Function.IsFixedPt.perm_zpow hfixed power
  rw [hiterate] at hpower
  exact hpower.symm

open scoped Classical in
/-- Classify a permutation orbit as either a fixed point or one nontrivial
cycle factor. -/
noncomputable def orbitClassify
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) :
    OrbitQuotient permutation ≃
      ({point // permutation point = point} ⊕
        permutation.cycleFactorsFinset) where
  toFun :=
    Quotient.lift
      (fun point =>
        if hfixed : permutation point = point then
          Sum.inl ⟨point, hfixed⟩
        else
          Sum.inr
            ⟨permutation.cycleOf point,
              Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
                (Equiv.Perm.mem_support.mpr hfixed)⟩)
      (by
        intro first second hsame
        by_cases hfirst :
            permutation first = first
        · have hequal :
              second = first :=
            sameCycle_eq_of_fixed hsame hfirst
          subst second
          rfl
        · have hsecond :
              ¬ permutation second = second := by
            intro hfixed
            have hequal :
                first = second :=
              sameCycle_eq_of_fixed
                hsame.symm hfixed
            subst second
            exact hfirst hfixed
          simp only [dite_eq_right hfirst,
            dite_eq_right hsecond]
          exact
            congrArg Sum.inr
              (Subtype.ext hsame.cycleOf_eq))
  invFun := fun classified =>
    match classified with
    | Sum.inl ⟨point, _⟩ => ⟦point⟧
    | Sum.inr ⟨cycle, hcycle⟩ =>
        ⟦((Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          hcycle).1.nonempty_support).choose⟧
  left_inv := by
    refine fun orbit =>
      Quotient.inductionOn orbit fun point => ?_
    by_cases hfixed :
        permutation point = point
    · simp [hfixed]
    · simp only [Quotient.lift_mk,
        dite_eq_right hfixed]
      let hnonempty :=
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr hfixed))).1.nonempty_support
      have hmember :
          hnonempty.choose ∈
            (permutation.cycleOf point).support :=
        hnonempty.choose_spec
      have hsame :
          permutation.SameCycle
            point hnonempty.choose :=
        (Equiv.Perm.mem_support_cycleOf_iff.mp
          hmember).1
      exact Quotient.sound hsame.symm
  right_inv := by
    rintro (⟨point, hfixed⟩ |
      ⟨cycle, hcycle⟩)
    · simp [hfixed]
    · let hnonempty :=
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          hcycle).1.nonempty_support
      have hmember :
          hnonempty.choose ∈ cycle.support :=
        hnonempty.choose_spec
      have hmoved :
          ¬ permutation hnonempty.choose =
              hnonempty.choose := by
        have hcycleMoved :
            cycle hnonempty.choose ≠
              hnonempty.choose :=
          Equiv.Perm.mem_support.mp hmember
        have hagree :
            cycle hnonempty.choose =
              permutation hnonempty.choose :=
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
            hcycle).2 hnonempty.choose hmember
        rw [hagree] at hcycleMoved
        exact hcycleMoved
      have hcycleEq :
          cycle =
            permutation.cycleOf hnonempty.choose :=
        Equiv.Perm.cycle_is_cycleOf
          hmember hcycle
      simp only [Quotient.lift_mk,
        dite_eq_right hmoved]
      exact
        congrArg Sum.inr
          (Subtype.ext hcycleEq.symm)

/-- The cardinality of the `SameCycle` quotient is the proof-side orbit
count. -/
theorem card_orbitQuotient
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) :
    Nat.card (OrbitQuotient permutation) =
      orbitCount permutation := by
  rw [Nat.card_congr (orbitClassify permutation),
    Nat.card_sum,
    orbitCount_eq_card_cycleFactorsFinset_add,
    Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,
    Fintype.card_coe]
  omega

/-- Any equivalence between orbit quotients gives equality of orbit counts. -/
theorem orbitCount_eq_of_orbitQuotient_equiv
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {first : Equiv.Perm α}
    {second : Equiv.Perm β}
    (equivalence :
      OrbitQuotient first ≃
        OrbitQuotient second) :
    orbitCount first = orbitCount second := by
  rw [← card_orbitQuotient first,
    ← card_orbitQuotient second]
  exact Nat.card_congr equivalence

/-- An intertwining equivalence transports all integer powers. -/
theorem zpow_conj_apply
    {first : Equiv.Perm α}
    {second : Equiv.Perm β}
    (equivalence : α ≃ β)
    (hintertwines :
      ∀ point,
        equivalence (first point) =
          second (equivalence point))
    (power : ℤ) (point : α) :
    equivalence ((first ^ power) point) =
      (second ^ power) (equivalence point) := by
  have hinverse :
      ∀ point,
        equivalence (first⁻¹ point) =
          second⁻¹ (equivalence point) := by
    intro point
    have h :=
      hintertwines (first⁻¹ point)
    rw [show first (first⁻¹ point) = point from
      Equiv.apply_symm_apply first point] at h
    calc
      equivalence (first⁻¹ point) =
          second⁻¹
            (second
              (equivalence (first⁻¹ point))) :=
        (Equiv.symm_apply_apply second _).symm
      _ = second⁻¹ (equivalence point) := by
        rw [← h]
  induction power using Int.induction_on with
  | zero =>
      simp
  | succ power induction =>
      have hfirst :
          (first ^ ((power : ℤ) + 1)) point =
            first ((first ^ (power : ℤ)) point) := by
        rw [add_comm, zpow_add, zpow_one]
        rfl
      rw [hfirst, hintertwines, induction]
      rw [show ((power : ℤ) + 1) =
          1 + (power : ℤ) by omega,
        zpow_add, zpow_one]
      rfl
  | pred power induction =>
      have hfirst :
          (first ^ (-(power : ℤ) - 1)) point =
            first⁻¹
              ((first ^ (-(power : ℤ))) point) := by
        rw [sub_eq_add_neg, add_comm,
          zpow_add, zpow_neg, zpow_one]
        rfl
      rw [hfirst, hinverse, induction]
      rw [show (-(power : ℤ) - 1) =
          -1 + -(power : ℤ) by omega,
        zpow_add]
      simp [Equiv.Perm.mul_apply]

/-- `SameCycle` is transported exactly by an intertwining equivalence. -/
theorem sameCycle_congr
    {first : Equiv.Perm α}
    {second : Equiv.Perm β}
    (equivalence : α ≃ β)
    (hintertwines :
      ∀ point,
        equivalence (first point) =
          second (equivalence point))
    (left right : α) :
    first.SameCycle left right ↔
      second.SameCycle
        (equivalence left) (equivalence right) := by
  constructor
  · rintro ⟨power, hpower⟩
    exact
      ⟨power, by
        rw [← zpow_conj_apply
          equivalence hintertwines, hpower]⟩
  · rintro ⟨power, hpower⟩
    refine ⟨power, equivalence.injective ?_⟩
    rw [zpow_conj_apply
      equivalence hintertwines, hpower]

/-- Orbit count is invariant under an intertwining equivalence, even when
the two permutations live on different finite types. -/
theorem orbitCount_conj_equiv
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {first : Equiv.Perm α}
    {second : Equiv.Perm β}
    (equivalence : α ≃ β)
    (hintertwines :
      ∀ point,
        equivalence (first point) =
          second (equivalence point)) :
    orbitCount first = orbitCount second := by
  refine
    orbitCount_eq_of_orbitQuotient_equiv
      (Quotient.congr equivalence
        (fun left right => ?_))
  exact
    sameCycle_congr equivalence
      hintertwines left right

end Undec.Core.Holant.Source.Permutation
