module

public import Undec.Core.Holant.Source.CombinatorialMap
public import Undec.Core.Holant.Source.PermutationOrbits
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Bridge from executable orbit counting to permutation orbits

`MapCode.countOrbits` is a bounded, proof-free computation over a table on
`Fin n`.  `Permutation.orbitCount` is the proof-side cycle count used by
relabeling and surgery arguments.  This module proves that the two notions
agree whenever the table is represented by a finite permutation.

The proof is split visibly into bounded-minimum semantics, finite orbit
coverage, uniqueness of class minima, and the final cardinality theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- The bounded orbit minimum never exceeds its initial numeric seed. -/
theorem orbitMinAux_le_seed {count : ℕ}
    (permutation : Fin count → Fin count) :
    ∀ fuel dart minimum,
      orbitMinAux permutation fuel dart minimum ≤ minimum := by
  intro fuel
  induction fuel with
  | zero =>
      intro dart minimum
      exact Nat.le_refl minimum
  | succ fuel induction =>
      intro dart minimum
      show
        orbitMinAux permutation fuel
            (permutation dart)
            (min minimum (permutation dart).val) ≤
          minimum
      exact
        (induction _ _).trans
          (Nat.min_le_left _ _)

/-- The bounded orbit minimum is below every positive iterate visited by
the available fuel. -/
theorem orbitMinAux_le_iterate {count : ℕ}
    (permutation : Fin count → Fin count) :
    ∀ fuel dart minimum iterate,
      1 ≤ iterate →
      iterate ≤ fuel →
      orbitMinAux permutation fuel dart minimum ≤
        (permutation^[iterate] dart).val := by
  intro fuel
  induction fuel with
  | zero =>
      intro dart minimum iterate hpositive hbound
      omega
  | succ fuel induction =>
      intro dart minimum iterate hpositive hbound
      show
        orbitMinAux permutation fuel
            (permutation dart)
            (min minimum (permutation dart).val) ≤
          (permutation^[iterate] dart).val
      match iterate, hpositive with
      | 1, _ =>
          calc
            orbitMinAux permutation fuel
                (permutation dart)
                (min minimum (permutation dart).val) ≤
                min minimum (permutation dart).val :=
              orbitMinAux_le_seed permutation _ _ _
            _ ≤ (permutation dart).val :=
              Nat.min_le_right _ _
            _ = (permutation^[1] dart).val := by
              simp
      | iterate + 2, _ =>
          have hiterate :
              permutation^[iterate + 2] dart =
                permutation^[iterate + 1]
                  (permutation dart) := by
            rw [Function.iterate_succ_apply]
          rw [hiterate]
          exact
            induction (permutation dart)
              (min minimum (permutation dart).val)
              (iterate + 1) (by omega) (by omega)

/-- The bounded orbit minimum is attained either by the initial seed or by
one of the visited positive iterates. -/
theorem orbitMinAux_attains {count : ℕ}
    (permutation : Fin count → Fin count) :
    ∀ fuel dart minimum,
      orbitMinAux permutation fuel dart minimum = minimum ∨
        ∃ iterate,
          1 ≤ iterate ∧
          iterate ≤ fuel ∧
          orbitMinAux permutation fuel dart minimum =
            (permutation^[iterate] dart).val := by
  intro fuel
  induction fuel with
  | zero =>
      intro dart minimum
      exact Or.inl rfl
  | succ fuel induction =>
      intro dart minimum
      have hunfold :
          orbitMinAux permutation (fuel + 1) dart minimum =
            orbitMinAux permutation fuel
              (permutation dart)
              (min minimum (permutation dart).val) :=
        rfl
      rcases induction
          (permutation dart)
          (min minimum (permutation dart).val) with
        hseed | ⟨iterate, hpositive, hbound, hvalue⟩
      · rcases Nat.le_total minimum (permutation dart).val with
          hminimum | hnext
        · left
          rw [hunfold, hseed, Nat.min_eq_left hminimum]
        · right
          refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
          rw [hunfold, hseed, Nat.min_eq_right hnext]
          simp
      · right
        refine
          ⟨iterate + 1, by omega, by omega, ?_⟩
        rw [hunfold, hvalue,
          Function.iterate_succ_apply]

/-- A table entry is selected by the executable predicate exactly when it
is no larger than every positive iterate inspected during the full bounded
run. -/
theorem isOrbitMin_iff {count : ℕ}
    (permutation : Fin count → Fin count)
    (dart : Fin count) :
    isOrbitMin permutation dart = true ↔
      ∀ iterate,
        1 ≤ iterate →
        iterate ≤ count →
        dart.val ≤ (permutation^[iterate] dart).val := by
  simp only [isOrbitMin, decide_eq_true_eq]
  constructor
  · intro hminimum iterate hpositive hbound
    calc
      dart.val =
          orbitMinAux permutation count dart dart.val :=
        hminimum.symm
      _ ≤ (permutation^[iterate] dart).val :=
        orbitMinAux_le_iterate permutation
          count dart dart.val iterate hpositive hbound
  · intro hlower
    rcases orbitMinAux_attains permutation
        count dart dart.val with
      hseed | ⟨iterate, hpositive, hbound, hvalue⟩
    · exact hseed
    · have hbelow :=
        orbitMinAux_le_seed permutation
          count dart dart.val
      have habove :=
        hlower iterate hpositive hbound
      omega

end MapCode

namespace Permutation

variable {count : ℕ}

/-- Powers of a permutation equivalence agree with iterates of an extensionally
equal table. -/
theorem iterate_agree
    (permutation : Equiv.Perm (Fin count))
    (table : Fin count → Fin count)
    (hagree : ∀ dart, permutation dart = table dart) :
    ∀ iterate dart,
      (permutation ^ iterate) dart =
        table^[iterate] dart := by
  intro iterate
  induction iterate with
  | zero =>
      intro dart
      simp
  | succ iterate induction =>
      intro dart
      rw [pow_succ', Equiv.Perm.mul_apply,
        Function.iterate_succ_apply', induction,
        hagree]

/-- Every point of a finite permutation has a positive period no larger
than the cardinality of its type. -/
theorem exists_period
    (permutation : Equiv.Perm (Fin count))
    (dart : Fin count) :
    ∃ period,
      1 ≤ period ∧
      period ≤ count ∧
      (permutation ^ period) dart = dart := by
  have hcard :
      Fintype.card (Fin count) <
        Fintype.card (Fin (count + 1)) := by
    simp
  obtain ⟨first, second, hdistinct, hequal⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun index : Fin (count + 1) =>
        (permutation ^ index.val) dart)
      hcard
  have hsecond : second.val ≤ count := by
    omega
  have hfirst : first.val ≤ count := by
    omega
  have hvalues : first.val ≠ second.val := by
    intro h
    exact hdistinct (Fin.ext h)
  rcases Nat.lt_or_ge first.val second.val with
    hlt | hge
  · refine
      ⟨second.val - first.val,
        by omega, by omega, ?_⟩
    apply (permutation ^ first.val).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add,
      show first.val + (second.val - first.val) =
          second.val by omega]
    exact hequal.symm
  · have hlt' : second.val < first.val := by
      omega
    refine
      ⟨first.val - second.val,
        by omega, by omega, ?_⟩
    apply (permutation ^ second.val).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add,
      show second.val + (first.val - second.val) =
          first.val by omega]
    exact hequal

/-- A power may be reduced modulo any positive period fixing the selected
point. -/
theorem pow_reduce
    (permutation : Equiv.Perm (Fin count))
    {dart : Fin count} {period : ℕ}
    (hfixed : (permutation ^ period) dart = dart) :
    ∀ iterate,
      (permutation ^ iterate) dart =
        (permutation ^ (iterate % period)) dart := by
  have hquotient :
      ∀ quotient,
        ((permutation ^ period) ^ quotient) dart =
          dart := by
    intro quotient
    induction quotient with
    | zero =>
        rfl
    | succ quotient induction =>
        rw [pow_succ, Equiv.Perm.mul_apply,
          hfixed, induction]
  intro iterate
  conv_lhs => rw [← Nat.div_add_mod iterate period]
  rw [pow_add, pow_mul_comm, Equiv.Perm.mul_apply,
    pow_mul, hquotient]

/-- Every member of an orbit of a permutation on `Fin count` is reached by
a nonnegative power no larger than `count`. -/
theorem sameCycle_exists_pow_le
    (permutation : Equiv.Perm (Fin count))
    (dart target : Fin count)
    (hsame : permutation.SameCycle dart target) :
    ∃ iterate,
      iterate ≤ count ∧
      (permutation ^ iterate) dart = target := by
  obtain ⟨period, hpositive, hbound, hfixed⟩ :=
    exists_period permutation dart
  obtain ⟨iterate, _hnonnegative, htarget⟩ :=
    hsame.exists_pow_eq'
  refine ⟨iterate % period, ?_, ?_⟩
  · have hperiodPositive : 0 < period :=
      Nat.zero_lt_of_lt hpositive
    have hmod := Nat.mod_lt iterate hperiodPositive
    exact (Nat.le_of_lt hmod).trans hbound
  · rw [← pow_reduce permutation hfixed iterate]
    exact htarget

/-- The executable bounded-minimum predicate is precisely minimality in the
`SameCycle` class. -/
theorem isOrbitMin_iff_sameCycle_min
    (permutation : Equiv.Perm (Fin count))
    (table : Fin count → Fin count)
    (hagree : ∀ dart, permutation dart = table dart)
    (dart : Fin count) :
    MapCode.isOrbitMin table dart = true ↔
      ∀ target,
        permutation.SameCycle dart target →
        dart ≤ target := by
  rw [MapCode.isOrbitMin_iff]
  constructor
  · intro hminimum target hsame
    obtain ⟨iterate, hbound, htarget⟩ :=
      sameCycle_exists_pow_le
        permutation dart target hsame
    match iterate with
    | 0 =>
        have hequal : dart = target := htarget
        exact hequal.le
    | iterate + 1 =>
        have hle :=
          hminimum (iterate + 1)
            (by omega) hbound
        rw [← iterate_agree permutation table
          hagree (iterate + 1) dart, htarget] at hle
        exact Fin.le_def.mpr hle
  · intro hminimum iterate hpositive hbound
    have hsame :
        permutation.SameCycle dart
          ((permutation ^ iterate) dart) :=
      ⟨iterate, by rw [zpow_natCast]⟩
    have hle := hminimum _ hsame
    rw [Fin.le_def,
      iterate_agree permutation table
        hagree iterate dart] at hle
    exact hle

/-- A point is the least numeric representative of its permutation orbit. -/
def IsClassMin
    (permutation : Equiv.Perm (Fin count))
    (dart : Fin count) : Prop :=
  ∀ target,
    permutation.SameCycle dart target →
      dart ≤ target

/-- A fixed point is the least member of its singleton orbit. -/
theorem isClassMin_of_fixed
    {permutation : Equiv.Perm (Fin count)}
    {dart : Fin count}
    (hfixed : permutation dart = dart) :
    IsClassMin permutation dart := by
  intro target hsame
  obtain ⟨power, hpower⟩ := hsame
  have hiterate :
      (permutation ^ power) dart = dart :=
    Function.IsFixedPt.perm_zpow hfixed power
  rw [hiterate] at hpower
  exact hpower ▸ le_refl dart

/-- Least representatives of moved orbits are in bijection with the
nontrivial cycle factors. -/
theorem card_classMin_moved
    (permutation : Equiv.Perm (Fin count))
    [DecidablePred (IsClassMin permutation)] :
    (Finset.univ.filter fun dart =>
      IsClassMin permutation dart ∧
        permutation dart ≠ dart).card =
      permutation.cycleFactorsFinset.card := by
  classical
  apply Finset.card_bij
    (fun dart _ => permutation.cycleOf dart)
  · intro dart hdart
    simp only [Finset.mem_filter] at hdart
    exact
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hdart.2.2)
  · intro first hfirst second hsecond hequal
    simp only [Finset.mem_filter] at hfirst hsecond
    have hsame :
        permutation.SameCycle first second := by
      have hmember :
          second ∈
            (permutation.cycleOf first).support := by
        rw [hequal,
          Equiv.Perm.mem_support_cycleOf_iff]
        exact
          ⟨Equiv.Perm.SameCycle.refl _ _,
            Equiv.Perm.mem_support.mpr
              hsecond.2.2⟩
      rw [Equiv.Perm.mem_support_cycleOf_iff] at hmember
      exact hmember.1
    exact
      le_antisymm
        (hfirst.2.1 second hsame)
        (hsecond.2.1 first hsame.symm)
  · intro cycle hcycle
    have hcycleProperty :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1
    have hnonempty : cycle.support.Nonempty :=
      hcycleProperty.nonempty_support
    let dart := cycle.support.min' hnonempty
    have hdartMember : dart ∈ cycle.support :=
      cycle.support.min'_mem hnonempty
    have hcycleEq :
        cycle = permutation.cycleOf dart :=
      Equiv.Perm.cycle_is_cycleOf
        hdartMember hcycle
    have hdartMoved :
        permutation dart ≠ dart := by
      have hcycleMoved :
          cycle dart ≠ dart :=
        Equiv.Perm.mem_support.mp hdartMember
      have hagree :
          cycle dart = permutation dart :=
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          hcycle).2 dart hdartMember
      rw [hagree] at hcycleMoved
      exact hcycleMoved
    refine ⟨dart, ?_, hcycleEq.symm⟩
    simp only [Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, hdartMoved⟩
    intro target hsame
    have htargetMember :
        target ∈
          (permutation.cycleOf dart).support := by
      rw [Equiv.Perm.mem_support_cycleOf_iff]
      exact
        ⟨hsame,
          Equiv.Perm.mem_support.mpr hdartMoved⟩
    rw [← hcycleEq] at htargetMember
    exact
      cycle.support.min'_le target htargetMember

/-- There is exactly one least numeric representative per orbit. -/
theorem card_classMin
    (permutation : Equiv.Perm (Fin count))
    [DecidablePred (IsClassMin permutation)] :
    (Finset.univ.filter fun dart =>
      IsClassMin permutation dart).card =
        orbitCount permutation := by
  classical
  rw [orbitCount_eq_card_cycleFactorsFinset_add]
  have hsplit :
      (Finset.univ.filter fun dart =>
        IsClassMin permutation dart) =
        (Finset.univ.filter fun dart =>
          IsClassMin permutation dart ∧
            permutation dart ≠ dart) ∪
        (Finset.univ.filter fun dart =>
          permutation dart = dart) := by
    ext dart
    simp only [Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hminimum
      by_cases hfixed :
          permutation dart = dart
      · exact Or.inr hfixed
      · exact Or.inl ⟨hminimum, hfixed⟩
    · rintro (⟨hminimum, _⟩ | hfixed)
      · exact hminimum
      · exact isClassMin_of_fixed hfixed
  rw [hsplit,
    Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro dart hmoved hfixed
      simp only [Finset.mem_filter] at hmoved hfixed
      exact hmoved.2.2 hfixed.2),
    card_classMin_moved permutation]
  congr 1
  rw [Fintype.card_subtype]

/-- The executable finite-table orbit counter agrees exactly with the
proof-side permutation orbit count. -/
theorem countOrbits_eq_orbitCount
    (permutation : Equiv.Perm (Fin count))
    (table : Fin count → Fin count)
    (hagree : ∀ dart, permutation dart = table dart) :
    MapCode.countOrbits table =
      orbitCount permutation := by
  classical
  rw [MapCode.countOrbits,
    ← card_classMin permutation]
  congr 1
  ext dart
  simp only [Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact
    isOrbitMin_iff_sameCycle_min
      permutation table hagree dart

end Permutation

end Undec.Core.Holant.Source
