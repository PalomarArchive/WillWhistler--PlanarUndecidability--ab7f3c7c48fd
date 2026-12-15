module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Orbit surgery under one transposition

Left-multiplying a finite permutation by `swap first second` exchanges two
incoming arrows.  It merges two distinct old cycles and splits one common
old cycle.  This module proves that statement through the finite
`SameCycle` quotient rather than through a cycle-factor census.

The proof has three reviewer-facing layers:

1. a trajectory witness showing that a swap joins two previously distinct
   cycles;
2. an exact quotient equivalence deleting one of the two joined old orbit
   classes;
3. the inverse split theorem, obtained by toggling with the same swap.

It is neutral finite-permutation infrastructure: there is no diagram, map,
Euler, genus, planarity, or colouring dependency.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- If two distinct points lie in different cycles of `permutation`, their
transposition joins them into one cycle of the left-multiplied
permutation. -/
theorem sameCycle_swap_mul_of_not_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α} {permutation : Equiv.Perm α}
    (hseparate :
      ¬permutation.SameCycle first second) :
    (Equiv.swap first second * permutation).SameCycle
      first second := by
  let joined :=
    Equiv.swap first second * permutation
  have hexistsReturn :
      ∃ power : ℕ,
        0 < power ∧
          (permutation ^ power) first = first := by
    refine
      ⟨orderOf permutation,
        orderOf_pos permutation, ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  let returnTime :=
    Nat.find hexistsReturn
  have hreturn :
      0 < returnTime ∧
        (permutation ^ returnTime) first = first :=
    Nat.find_spec hexistsReturn
  have hminimal :
      ∀ power,
        0 < power →
        power < returnTime →
        (permutation ^ power) first ≠ first := by
    intro power hpositive hless hequal
    have hleast :
        returnTime ≤ power :=
      Nat.find_min' hexistsReturn
        ⟨hpositive, hequal⟩
    omega
  have hneverSecond :
      ∀ power : ℕ,
        (permutation ^ power) first ≠ second := by
    intro power hequal
    apply hseparate
    refine ⟨power, ?_⟩
    simpa using hequal
  have htrajectory :
      ∀ power,
        power < returnTime →
        (joined ^ power) first =
          (permutation ^ power) first := by
    intro power
    induction power with
    | zero =>
        intro _
        rfl
    | succ power inductionHypothesis =>
        intro hless
        have hpowerLess :
            power < returnTime := by
          omega
        have hpositive :
            0 < power + 1 :=
          Nat.succ_pos power
        have hnotFirst :
            (permutation ^ (power + 1)) first ≠
              first :=
          hminimal (power + 1)
            hpositive hless
        have hnotSecond :
            (permutation ^ (power + 1)) first ≠
              second :=
          hneverSecond (power + 1)
        rw [pow_succ', Equiv.Perm.mul_apply,
          inductionHypothesis hpowerLess]
        change
          Equiv.swap first second
              (permutation
                ((permutation ^ power) first)) =
            (permutation ^ (power + 1)) first
        rw [show
            permutation
                ((permutation ^ power) first) =
              (permutation ^ (power + 1)) first by
          rw [pow_succ',
            Equiv.Perm.mul_apply]]
        exact
          Equiv.swap_apply_of_ne_of_ne
            hnotFirst hnotSecond
  obtain ⟨predecessorTime, htime⟩ :
      ∃ predecessorTime,
        returnTime = predecessorTime + 1 :=
    ⟨returnTime - 1, by omega⟩
  have hjoinedPower :
      (joined ^ returnTime) first = second := by
    have hpredecessorLess :
        predecessorTime < returnTime := by
      omega
    rw [htime, pow_succ',
      Equiv.Perm.mul_apply,
      htrajectory predecessorTime
        hpredecessorLess]
    change
      Equiv.swap first second
          (permutation
            ((permutation ^ predecessorTime) first)) =
        second
    rw [show
        permutation
            ((permutation ^ predecessorTime) first) =
          (permutation ^ returnTime) first by
      rw [htime, pow_succ',
        Equiv.Perm.mul_apply]]
    rw [hreturn.2,
      Equiv.swap_apply_left]
  refine ⟨returnTime, ?_⟩
  simpa [joined] using hjoinedPower

/-- Under a merge swap, every old cycle is contained in one new cycle. -/
theorem sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α} {permutation : Equiv.Perm α}
    (hseparate :
      ¬permutation.SameCycle first second)
    {left right : α}
    (hsame : permutation.SameCycle left right) :
    (Equiv.swap first second * permutation).SameCycle
      left right := by
  let joined :=
    Equiv.swap first second * permutation
  have hselectedJoined :
      joined.SameCycle first second := by
    exact
      sameCycle_swap_mul_of_not_sameCycle
        hseparate
  apply
    (eqvGen_orbitStep_iff_sameCycle
      joined left right).mp
  apply
    eqvGen_map_of_rel
      (fun point => point)
      (sourceRelation := OrbitStep permutation)
      (targetRelation := OrbitStep joined)
  · intro source target hstep
    change permutation source = target at hstep
    subst target
    apply
      (eqvGen_orbitStep_iff_sameCycle
        joined source (permutation source)).mpr
    by_cases hfirst :
        permutation source = first
    · have hsourceSecond :
          joined source = second := by
        simp [joined, Equiv.Perm.mul_apply,
          hfirst]
      rw [hfirst]
      have hstepCycle :
          joined.SameCycle source second :=
        ⟨1, by simpa using hsourceSecond⟩
      exact
        hstepCycle.trans
          hselectedJoined.symm
    · by_cases hsecond :
          permutation source = second
      · have hsourceFirst :
            joined source = first := by
          simp [joined, Equiv.Perm.mul_apply,
            hsecond]
        rw [hsecond]
        have hstepCycle :
            joined.SameCycle source first :=
          ⟨1, by simpa using hsourceFirst⟩
        exact
          hstepCycle.trans
            hselectedJoined
      · have hunchanged :
            joined source =
              permutation source := by
          simp [joined, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne
              hfirst hsecond]
        exact
          ⟨1, by simpa using hunchanged⟩
  · exact
      (eqvGen_orbitStep_iff_sameCycle
        permutation left right).mpr hsame

/-! ## The quotient obtained by joining two old orbit classes -/

/-- Replace the old orbit class of `second` by the old orbit class of
`first`, leaving every other old orbit class unchanged. -/
noncomputable def normaliseMergedOrbit
    (permutation : Equiv.Perm α)
    (first second : α)
    (orbit : OrbitQuotient permutation) :
    OrbitQuotient permutation := by
  letI :
      DecidableEq
        (OrbitQuotient permutation) :=
    Classical.decEq _
  exact
    if orbit =
        (⟦second⟧ : OrbitQuotient permutation)
    then
      (⟦first⟧ : OrbitQuotient permutation)
    else orbit

/-- Separation of the selected old cycles is exactly inequality of their
two old orbit classes. -/
theorem orbitClass_ne_of_not_sameCycle
    {permutation : Equiv.Perm α}
    {first second : α}
    (hseparate :
      ¬permutation.SameCycle first second) :
    (⟦first⟧ : OrbitQuotient permutation) ≠
      (⟦second⟧ : OrbitQuotient permutation) := by
  intro hequal
  exact hseparate (Quotient.exact hequal)

@[simp]
theorem normaliseMergedOrbit_second
    (permutation : Equiv.Perm α)
    (first second : α) :
    normaliseMergedOrbit
        permutation first second
        (⟦second⟧ : OrbitQuotient permutation) =
      (⟦first⟧ : OrbitQuotient permutation) := by
  simp [normaliseMergedOrbit]

@[simp]
theorem normaliseMergedOrbit_first
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second) :
    normaliseMergedOrbit
        permutation first second
        (⟦first⟧ : OrbitQuotient permutation) =
      (⟦first⟧ : OrbitQuotient permutation) := by
  simp [normaliseMergedOrbit,
    orbitClass_ne_of_not_sameCycle hseparate]

/-- Normalisation never returns the removed old class of `second`. -/
theorem normaliseMergedOrbit_ne_second
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second)
    (orbit : OrbitQuotient permutation) :
    normaliseMergedOrbit
        permutation first second orbit ≠
      (⟦second⟧ : OrbitQuotient permutation) := by
  by_cases hsecond :
      orbit =
        (⟦second⟧ :
          OrbitQuotient permutation)
  · simp [normaliseMergedOrbit, hsecond,
      orbitClass_ne_of_not_sameCycle
        hseparate]
  · simp [normaliseMergedOrbit,
      hsecond]

/-- One step of the joined permutation preserves the normalised old orbit
class.  At the two exchanged incoming arrows this is exactly the
identification of the old `first` and `second` classes. -/
theorem normaliseMergedOrbit_joined_step
    [Fintype α] [DecidableEq α]
    {permutation : Equiv.Perm α}
    {first second point : α}
    (hseparate :
      ¬permutation.SameCycle first second) :
    normaliseMergedOrbit
        permutation first second
        (⟦point⟧ : OrbitQuotient permutation) =
      normaliseMergedOrbit
        permutation first second
        (⟦(Equiv.swap first second *
            permutation) point⟧ :
          OrbitQuotient permutation) := by
  let joined :=
    Equiv.swap first second * permutation
  by_cases hfirst :
      permutation point = first
  · have hpointFirst :
        (⟦point⟧ :
            OrbitQuotient permutation) =
          (⟦first⟧ :
            OrbitQuotient permutation) := by
      apply Quotient.sound
      exact ⟨1, by simpa using hfirst⟩
    have hjoined :
        joined point = second := by
      simp [joined, Equiv.Perm.mul_apply,
        hfirst]
    change
      normaliseMergedOrbit
          permutation first second
          (⟦point⟧ :
            OrbitQuotient permutation) =
        normaliseMergedOrbit
          permutation first second
          (⟦joined point⟧ :
            OrbitQuotient permutation)
    rw [hpointFirst, hjoined,
      normaliseMergedOrbit_first
        permutation first second hseparate,
      normaliseMergedOrbit_second]
  · by_cases hsecond :
        permutation point = second
    · have hpointSecond :
          (⟦point⟧ :
              OrbitQuotient permutation) =
            (⟦second⟧ :
              OrbitQuotient permutation) := by
        apply Quotient.sound
        exact ⟨1, by simpa using hsecond⟩
      have hjoined :
          joined point = first := by
        simp [joined, Equiv.Perm.mul_apply,
          hsecond]
      change
        normaliseMergedOrbit
            permutation first second
            (⟦point⟧ :
              OrbitQuotient permutation) =
          normaliseMergedOrbit
            permutation first second
            (⟦joined point⟧ :
              OrbitQuotient permutation)
      rw [hpointSecond, hjoined,
        normaliseMergedOrbit_second,
        normaliseMergedOrbit_first
          permutation first second hseparate]
    · have hjoined :
          joined point = permutation point := by
        simp [joined, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            hfirst hsecond]
      have hsame :
          (⟦point⟧ :
              OrbitQuotient permutation) =
            (⟦permutation point⟧ :
              OrbitQuotient permutation) := by
        apply Quotient.sound
        exact ⟨1, rfl⟩
      change
        normaliseMergedOrbit
            permutation first second
            (⟦point⟧ :
              OrbitQuotient permutation) =
          normaliseMergedOrbit
            permutation first second
            (⟦joined point⟧ :
              OrbitQuotient permutation)
      rw [hjoined, hsame]

/-- Points in one joined cycle have the same normalised old orbit class. -/
theorem normaliseMergedOrbit_eq_of_joined_sameCycle
    [Fintype α] [DecidableEq α]
    {permutation : Equiv.Perm α}
    {first second left right : α}
    (hseparate :
      ¬permutation.SameCycle first second)
    (hsame :
      (Equiv.swap first second *
        permutation).SameCycle left right) :
    normaliseMergedOrbit
        permutation first second
        (⟦left⟧ : OrbitQuotient permutation) =
      normaliseMergedOrbit
        permutation first second
        (⟦right⟧ : OrbitQuotient permutation) := by
  let joined :=
    Equiv.swap first second * permutation
  have hpath :
      Relation.EqvGen
        (OrbitStep joined) left right :=
    (eqvGen_orbitStep_iff_sameCycle
      joined left right).mpr hsame
  have hmapped :
      Relation.EqvGen (· = ·)
        (normaliseMergedOrbit
          permutation first second
          (⟦left⟧ :
            OrbitQuotient permutation))
        (normaliseMergedOrbit
          permutation first second
          (⟦right⟧ :
            OrbitQuotient permutation)) := by
    apply
      eqvGen_map_of_rel
        (fun point =>
          normaliseMergedOrbit
            permutation first second
            (⟦point⟧ :
              OrbitQuotient permutation))
        (sourceRelation := OrbitStep joined)
        (targetRelation := (· = ·))
    · intro source target hstep
      change joined source = target at hstep
      subst target
      exact
        Relation.EqvGen.rel _ _
          (normaliseMergedOrbit_joined_step
            hseparate)
    · exact hpath
  have hcollapse :
      ∀ {source target :
          OrbitQuotient permutation},
        Relation.EqvGen (· = ·)
            source target →
          source = target := by
    intro source target hrelated
    induction hrelated with
    | rel source target hequal =>
        exact hequal
    | refl point =>
        rfl
    | symm source target _
        inductionHypothesis =>
        exact inductionHypothesis.symm
    | trans source middle target _ _
        firstInduction secondInduction =>
        exact firstInduction.trans
          secondInduction
  exact hcollapse hmapped

/-- Canonical map from old orbit classes to joined orbit classes. -/
noncomputable def oldOrbitToJoinedOrbit
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second) :
    OrbitQuotient permutation →
      OrbitQuotient
        (Equiv.swap first second * permutation) :=
  Quotient.lift
    (fun point =>
      (⟦point⟧ :
        OrbitQuotient
          (Equiv.swap first second *
            permutation)))
    (by
      intro left right hsame
      apply Quotient.sound
      exact
        sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
          hseparate hsame)

/-- Canonical map from joined orbit classes to old orbit classes with the
old class of `second` removed. -/
noncomputable def joinedOrbitToOldComplement
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second) :
    OrbitQuotient
        (Equiv.swap first second * permutation) →
      {orbit : OrbitQuotient permutation //
        orbit ≠
          (⟦second⟧ :
            OrbitQuotient permutation)} :=
  Quotient.lift
    (fun point =>
      ⟨normaliseMergedOrbit
          permutation first second
          (⟦point⟧ :
            OrbitQuotient permutation),
        normaliseMergedOrbit_ne_second
          permutation first second
          hseparate _⟩)
    (by
      intro left right hsame
      apply Subtype.ext
      exact
        normaliseMergedOrbit_eq_of_joined_sameCycle
          hseparate hsame)

@[simp]
theorem oldOrbitToJoinedOrbit_mk
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second)
    (point : α) :
    oldOrbitToJoinedOrbit
        permutation first second hseparate
        (⟦point⟧ : OrbitQuotient permutation) =
      (⟦point⟧ :
        OrbitQuotient
          (Equiv.swap first second *
            permutation)) :=
  rfl

@[simp]
theorem joinedOrbitToOldComplement_mk_val
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second)
    (point : α) :
    (joinedOrbitToOldComplement
      permutation first second hseparate
      (⟦point⟧ :
        OrbitQuotient
          (Equiv.swap first second *
            permutation))).val =
      normaliseMergedOrbit
        permutation first second
        (⟦point⟧ :
          OrbitQuotient permutation) :=
  rfl

/-- Mapping an old orbit to the joined quotient and then back performs
exactly the displayed normalisation of the two selected old classes. -/
theorem joinedOrbitToOldComplement_oldOrbitToJoinedOrbit_val
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second)
    (orbit : OrbitQuotient permutation) :
    (joinedOrbitToOldComplement
      permutation first second hseparate
      (oldOrbitToJoinedOrbit
        permutation first second hseparate
        orbit)).val =
      normaliseMergedOrbit
        permutation first second orbit := by
  refine Quotient.inductionOn orbit ?_
  intro point
  rfl

/-- Mapping a joined orbit through the normalised old quotient and back is
the identity joined orbit. -/
theorem oldOrbitToJoinedOrbit_joinedOrbitToOldComplement
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second)
    (orbit :
      OrbitQuotient
        (Equiv.swap first second * permutation)) :
    oldOrbitToJoinedOrbit
        permutation first second hseparate
        (joinedOrbitToOldComplement
          permutation first second hseparate orbit).val =
      orbit := by
  refine Quotient.inductionOn orbit ?_
  intro point
  change
    oldOrbitToJoinedOrbit
        permutation first second hseparate
        (normaliseMergedOrbit
          permutation first second
          (⟦point⟧ :
            OrbitQuotient permutation)) =
      (⟦point⟧ :
        OrbitQuotient
          (Equiv.swap first second *
            permutation))
  by_cases hsecondClass :
      (⟦point⟧ :
          OrbitQuotient permutation) =
        (⟦second⟧ :
          OrbitQuotient permutation)
  · rw [show
      normaliseMergedOrbit
          permutation first second
          (⟦point⟧ :
            OrbitQuotient permutation) =
        (⟦first⟧ :
          OrbitQuotient permutation) by
      simp [normaliseMergedOrbit,
        hsecondClass]]
    rw [oldOrbitToJoinedOrbit_mk]
    apply Quotient.sound
    have hpointSecond :
        permutation.SameCycle point second :=
      Quotient.exact hsecondClass
    have hjoinedPointSecond :
        (Equiv.swap first second *
          permutation).SameCycle point second :=
      sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
        hseparate hpointSecond
    have hjoinedFirstSecond :
        (Equiv.swap first second *
          permutation).SameCycle first second :=
      sameCycle_swap_mul_of_not_sameCycle
        hseparate
    exact
      hjoinedFirstSecond.trans
        hjoinedPointSecond.symm
  · rw [show
      normaliseMergedOrbit
          permutation first second
          (⟦point⟧ :
            OrbitQuotient permutation) =
        (⟦point⟧ :
          OrbitQuotient permutation) by
      simp [normaliseMergedOrbit,
        hsecondClass]]
    rw [oldOrbitToJoinedOrbit_mk]

/-- Joining two distinct old permutation orbits removes exactly the old
class of `second`; all other old orbit classes are canonical
representatives of the joined orbits. -/
noncomputable def mergeOrbitQuotientEquiv
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hseparate :
      ¬permutation.SameCycle first second) :
    OrbitQuotient
        (Equiv.swap first second * permutation) ≃
      {orbit : OrbitQuotient permutation //
        orbit ≠
          (⟦second⟧ :
            OrbitQuotient permutation)} where
  toFun :=
    joinedOrbitToOldComplement
      permutation first second hseparate
  invFun := fun orbit =>
    oldOrbitToJoinedOrbit
      permutation first second hseparate orbit.val
  left_inv :=
    oldOrbitToJoinedOrbit_joinedOrbitToOldComplement
      permutation first second hseparate
  right_inv := by
    intro orbit
    apply Subtype.ext
    rw [
      joinedOrbitToOldComplement_oldOrbitToJoinedOrbit_val]
    exact
      ite_eq_right orbit.prop

/-! A finite-cardinality helper kept explicit so the merge count does not
depend on a particular `Fintype` chosen for a quotient. -/

/-- A type is the disjoint sum of the complement of one displayed point
and one singleton. -/
noncomputable def complementSumUnitEquiv
    {β : Type*} (point : β) :
    {candidate : β // candidate ≠ point} ⊕ Unit ≃ β := by
  classical
  exact
    { toFun := fun candidate =>
        match candidate with
        | Sum.inl survivor => survivor.val
        | Sum.inr _ => point
      invFun := fun candidate =>
        if hequal : candidate = point then
          Sum.inr ()
        else
          Sum.inl ⟨candidate, hequal⟩
      left_inv := by
        intro candidate
        cases candidate with
        | inl survivor =>
            simp [survivor.prop]
        | inr singleton =>
            cases singleton
            simp
      right_inv := by
        intro candidate
        by_cases hequal : candidate = point
        · simp [hequal]
        · simp [hequal] }

/-! ## Exact orbit-count change -/

/-- **Transposition merge.** Left-multiplying by a swap of points in
distinct cycles decreases the orbit count by exactly one. -/
theorem orbitCount_swap_mul_of_not_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hseparate :
      ¬permutation.SameCycle first second) :
    orbitCount
        (Equiv.swap first second * permutation) + 1 =
      orbitCount permutation := by
  rw [← card_orbitQuotient,
    ← card_orbitQuotient]
  rw [Nat.card_congr
    (mergeOrbitQuotientEquiv
      permutation first second hseparate)]
  have hcard :=
    Nat.card_congr
      (complementSumUnitEquiv
        (⟦second⟧ :
          OrbitQuotient permutation))
  rw [Nat.card_sum,
    show Nat.card Unit = 1 from
      Nat.card_unique] at hcard
  exact hcard

/-- Distinct points in one finite permutation cycle are connected by a
strictly positive natural power. -/
theorem sameCycle_exists_pos_pow
    [Fintype α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second)
    (hsame :
      permutation.SameCycle first second) :
    ∃ power : ℕ,
      0 < power ∧
        (permutation ^ power) first = second := by
  obtain ⟨power, _, hpower⟩ :=
    hsame.exists_pow_eq'
  refine ⟨power, ?_, hpower⟩
  rcases Nat.eq_zero_or_pos power with
    rfl | hpositive
  · rw [pow_zero] at hpower
    exact absurd hpower hdistinct
  · exact hpositive

/-- **Transposition toggle.** Swapping two distinct points in one old
cycle places them in different cycles of the new permutation. -/
theorem not_sameCycle_swap_mul_of_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second)
    (hsame :
      permutation.SameCycle first second) :
    ¬(Equiv.swap first second *
      permutation).SameCycle first second := by
  classical
  intro hjoined
  have hexists :
      ∃ power : ℕ,
        0 < power ∧
          (permutation ^ power) first =
            second :=
    sameCycle_exists_pos_pow
      hdistinct hsame
  let firstHit :=
    Nat.find hexists
  have hfirstHit :
      0 < firstHit ∧
        (permutation ^ firstHit) first =
          second :=
    Nat.find_spec hexists
  have hminimal :
      ∀ power,
        0 < power →
        power < firstHit →
        (permutation ^ power) first ≠
          second := by
    intro power hpositive hless hequal
    exact
      absurd ⟨hpositive, hequal⟩
        (Nat.find_min hexists hless)
  have havoid :
      ∀ power,
        0 < power →
        power < firstHit →
        (permutation ^ power) first ≠ first ∧
          (permutation ^ power) first ≠
            second := by
    intro power hpositive hless
    refine
      ⟨?_,
        hminimal power hpositive hless⟩
    intro hreturns
    have hremaining :
        (permutation ^ (firstHit - power))
            ((permutation ^ power) first) =
          second := by
      rw [← Equiv.Perm.mul_apply,
        ← pow_add,
        Nat.sub_add_cancel
          (Nat.le_of_lt hless)]
      exact hfirstHit.2
    rw [hreturns] at hremaining
    rcases
        Nat.eq_zero_or_pos
          (firstHit - power) with
      hzero | hpositiveRemaining
    · rw [hzero, pow_zero] at hremaining
      exact hdistinct hremaining
    · exact
        hminimal
          (firstHit - power)
          hpositiveRemaining
          (by omega)
          hremaining
  let split :=
    Equiv.swap first second * permutation
  have htrajectory :
      ∀ power,
        power < firstHit →
        (split ^ power) first =
          (permutation ^ power) first := by
    intro power
    induction power with
    | zero =>
        intro _
        rfl
    | succ power inductionHypothesis =>
        intro hless
        have hpowerLess :
            power < firstHit := by
          omega
        have hnext :
            permutation
                ((permutation ^ power) first) =
              (permutation ^ (power + 1)) first := by
          rw [pow_succ',
            Equiv.Perm.mul_apply]
        obtain ⟨hnotFirst, hnotSecond⟩ :=
          havoid (power + 1)
            (Nat.succ_pos power) hless
        rw [pow_succ',
          Equiv.Perm.mul_apply,
          inductionHypothesis hpowerLess]
        change
          Equiv.swap first second
              (permutation
                ((permutation ^ power) first)) =
            (permutation ^ (power + 1)) first
        rw [hnext]
        exact
          Equiv.swap_apply_of_ne_of_ne
            hnotFirst hnotSecond
  have hreturns :
      (split ^ firstHit) first = first := by
    obtain ⟨predecessorTime, htime⟩ :
        ∃ predecessorTime,
          firstHit = predecessorTime + 1 :=
      ⟨firstHit - 1, by omega⟩
    have hnext :
        permutation
            ((permutation ^ predecessorTime)
              first) =
          (permutation ^ (predecessorTime + 1))
            first := by
      rw [pow_succ',
        Equiv.Perm.mul_apply]
    rw [htime, pow_succ',
      Equiv.Perm.mul_apply,
      htrajectory predecessorTime
        (by omega)]
    change
      Equiv.swap first second
          (permutation
            ((permutation ^ predecessorTime)
              first)) =
        first
    rw [hnext, ← htime, hfirstHit.2]
    exact
      Equiv.swap_apply_right first second
  have hperiodic :
      ∀ quotient,
        (split ^ (quotient * firstHit))
            first =
          first := by
    intro quotient
    induction quotient with
    | zero =>
        simp
    | succ quotient inductionHypothesis =>
        rw [Nat.succ_mul, pow_add,
          Equiv.Perm.mul_apply,
          hreturns,
          inductionHypothesis]
  have horbit :
      ∀ power,
        (split ^ power) first =
          (permutation ^ (power % firstHit))
            first := by
    intro power
    have hdecompose :
        power % firstHit +
            power / firstHit * firstHit =
          power :=
      Nat.mod_add_div' power firstHit
    conv_lhs => rw [← hdecompose]
    rw [pow_add,
      Equiv.Perm.mul_apply,
      hperiodic (power / firstHit),
      htrajectory (power % firstHit)
        (Nat.mod_lt power hfirstHit.1)]
  obtain ⟨power, _, hpower⟩ :=
    hjoined.exists_pow_eq'
  rw [horbit power] at hpower
  rcases
      Nat.eq_zero_or_pos
        (power % firstHit) with
    hzero | hpositive
  · rw [hzero, pow_zero] at hpower
    exact hdistinct hpower
  · exact
      hminimal
        (power % firstHit)
        hpositive
        (Nat.mod_lt power hfirstHit.1)
        hpower

/-- **Transposition split.** Left-multiplying by a swap of two distinct
points in one cycle increases the orbit count by exactly one. -/
theorem orbitCount_swap_mul_of_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second)
    (hsame :
      permutation.SameCycle first second) :
    orbitCount
        (Equiv.swap first second * permutation) =
      orbitCount permutation + 1 := by
  have htoggle :=
    not_sameCycle_swap_mul_of_sameCycle
      hdistinct hsame
  have hmerge :=
    orbitCount_swap_mul_of_not_sameCycle
      htoggle
  rw [← mul_assoc,
    Equiv.swap_mul_self, one_mul] at hmerge
  omega

/-- The exact transposition dichotomy, with direction decided by the old
`SameCycle` relation. -/
theorem orbitCount_swap_mul
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second) :
    orbitCount
        (Equiv.swap first second * permutation) + 1 =
        orbitCount permutation ∨
      orbitCount
          (Equiv.swap first second * permutation) =
        orbitCount permutation + 1 := by
  by_cases hsame :
      permutation.SameCycle first second
  · exact Or.inr
      (orbitCount_swap_mul_of_sameCycle
        hdistinct hsame)
  · exact Or.inl
      (orbitCount_swap_mul_of_not_sameCycle
        hsame)

/-! ## Right-multiplication forms

Face permutations naturally have the form `rotation * pairing`, so the
Euler argument below needs the same surgery theorem with the swap on the
right.  Inversion turns right multiplication into the already-audited
left-multiplication statement; these deliberately short adapters make that
dependency visible to a reviewer.
-/

/-- Right-multiplying by a swap of points in distinct cycles decreases the
orbit count by exactly one. -/
theorem orbitCount_mul_swap_of_not_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hseparate :
      ¬ permutation.SameCycle first second) :
    orbitCount
        (permutation * Equiv.swap first second) + 1 =
      orbitCount permutation := by
  have hinverseCount :
      orbitCount
          (permutation * Equiv.swap first second) =
        orbitCount
          (Equiv.swap first second *
            permutation⁻¹) := by
    conv_lhs => rw [← orbitCount_inv]
    rfl
  rw [hinverseCount, ← orbitCount_inv permutation]
  exact
    orbitCount_swap_mul_of_not_sameCycle
      (by
        intro hinverseSame
        exact hseparate
          (Equiv.Perm.sameCycle_inv.mp
            hinverseSame))

/-- Right-multiplying by a swap of two distinct points in one cycle
increases the orbit count by exactly one. -/
theorem orbitCount_mul_swap_of_sameCycle
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second)
    (hsame :
      permutation.SameCycle first second) :
    orbitCount
        (permutation * Equiv.swap first second) =
      orbitCount permutation + 1 := by
  have hinverseCount :
      orbitCount
          (permutation * Equiv.swap first second) =
        orbitCount
          (Equiv.swap first second *
            permutation⁻¹) := by
    conv_lhs => rw [← orbitCount_inv]
    rfl
  rw [hinverseCount, ← orbitCount_inv permutation]
  exact
    orbitCount_swap_mul_of_sameCycle
      hdistinct
      (Equiv.Perm.sameCycle_inv.mpr hsame)

/-- The exact right-transposition dichotomy, with direction decided by the
old `SameCycle` relation. -/
theorem orbitCount_mul_swap
    [Fintype α] [DecidableEq α]
    {first second : α}
    {permutation : Equiv.Perm α}
    (hdistinct : first ≠ second) :
    orbitCount
          (permutation * Equiv.swap first second) + 1 =
        orbitCount permutation ∨
      orbitCount
          (permutation * Equiv.swap first second) =
        orbitCount permutation + 1 := by
  by_cases hsame :
      permutation.SameCycle first second
  · exact Or.inr
      (orbitCount_mul_swap_of_sameCycle
        hdistinct hsame)
  · exact Or.inl
      (orbitCount_mul_swap_of_not_sameCycle
        hsame)

end Undec.Core.Holant.Source.Permutation
