module

public import Undec.Core.Holant.Source.CombinatorialComponents
public import Undec.Core.Holant.Source.MapPermutations
public import Mathlib.Data.Finset.Card

/-!
# Proof-side component reachability for finite combinatorial maps

`MapCode.reachableFrom` is the executable bounded closure used by the source
checker.  Component surgery is easier to audit against the reflexive,
transitive, and equivalence closures of the elementary rotation/pairing
step.  This module proves the exact bridge.

The key finite argument is explicit: an inflationary closure starting from
one of `n` darts must stabilise by round `n`, since every non-stationary
round strictly increases the reached-set cardinality.  No component count,
quotient cardinality, genus, or substitution theorem is stated here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- One forward dart step: vertex rotation or edge pairing. -/
def ComponentStep (code : MapCode)
    (source target : Fin code.dartCount) : Prop :=
  code.rotation source = target ∨
    code.pairing source = target

/-- A reached set is contained in its next closure round. -/
theorem subset_reachRound (code : MapCode)
    (reached : Finset (Fin code.dartCount)) :
    reached ⊆ code.reachRound reached := by
  intro dart hdart
  exact Finset.mem_union_left _ hdart

/-- One closure round is monotone in the reached set. -/
theorem reachRound_mono (code : MapCode) :
    Monotone code.reachRound := by
  intro first second hsubset dart hdart
  simp only [reachRound, Finset.mem_union,
    Finset.mem_biUnion] at hdart ⊢
  rcases hdart with hdart | ⟨source, hsource, hstep⟩
  · exact Or.inl (hsubset hdart)
  · exact Or.inr
      ⟨source, hsubset hsource, hstep⟩

/-- Successive iterates of finite closure form an increasing chain. -/
theorem iterate_reachRound_subset_succ
    (code : MapCode)
    (rounds : ℕ)
    (initial : Finset (Fin code.dartCount)) :
    (code.reachRound^[rounds]) initial ⊆
      (code.reachRound^[rounds + 1]) initial := by
  rw [show rounds + 1 = rounds.succ by omega,
    Function.iterate_succ_apply']
  exact code.subset_reachRound _

/-- Once two consecutive closure iterates agree, all equally shifted
consecutive iterates agree. -/
theorem iterate_reachRound_eq_succ_of_eq
    (code : MapCode)
    (initial : Finset (Fin code.dartCount))
    {rounds : ℕ}
    (hequal :
      (code.reachRound^[rounds]) initial =
        (code.reachRound^[rounds + 1]) initial)
    (shift : ℕ) :
    (code.reachRound^[rounds + shift]) initial =
      (code.reachRound^[rounds + shift + 1]) initial := by
  calc
    (code.reachRound^[rounds + shift]) initial =
        (code.reachRound^[shift])
          ((code.reachRound^[rounds]) initial) := by
      rw [show rounds + shift =
        shift + rounds by omega,
        Function.iterate_add_apply]
    _ = (code.reachRound^[shift])
          ((code.reachRound^[rounds + 1])
            initial) := by
      exact congrArg
        (code.reachRound^[shift]) hequal
    _ = (code.reachRound^[rounds + shift + 1])
          initial := by
      rw [show rounds + shift + 1 =
        shift + (rounds + 1) by omega]
      exact
        (Function.iterate_add_apply
          code.reachRound shift (rounds + 1)
          initial).symm

/-- Starting from one dart, the closure has stabilised after
`dartCount` rounds. -/
theorem reachRound_reachableFrom
    (code : MapCode)
    (start : Fin code.dartCount) :
    code.reachRound (code.reachableFrom start) =
      code.reachableFrom start := by
  let reached : ℕ → Finset (Fin code.dartCount) :=
    fun rounds =>
      (code.reachRound^[rounds]) {start}
  have hstepSubset (rounds : ℕ) :
      reached rounds ⊆ reached (rounds + 1) := by
    exact code.iterate_reachRound_subset_succ
      rounds {start}
  by_contra hnotFixed
  have hlast :
      reached code.dartCount ≠
        reached (code.dartCount + 1) := by
    intro hequal
    apply hnotFixed
    unfold reachableFrom
    have hsucc :
        reached (code.dartCount + 1) =
          code.reachRound
            (reached code.dartCount) := by
      simp only [reached,
        show code.dartCount + 1 =
          code.dartCount.succ by omega,
        Function.iterate_succ_apply']
    change
      code.reachRound
          (reached code.dartCount) =
        reached code.dartCount
    rw [← hsucc, hequal]
  have hstrict :
      ∀ rounds, rounds ≤ code.dartCount →
        reached rounds ⊂ reached (rounds + 1) := by
    intro rounds hrounds
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨hstepSubset rounds, ?_⟩
    intro hequal
    have hpersist :=
      code.iterate_reachRound_eq_succ_of_eq
        {start} hequal (code.dartCount - rounds)
    have hsum :
        rounds + (code.dartCount - rounds) =
          code.dartCount := by
      omega
    rw [hsum] at hpersist
    exact hlast hpersist
  have hcard :
      ∀ rounds, rounds ≤ code.dartCount →
        rounds + 1 ≤ (reached rounds).card := by
    intro rounds hrounds
    induction rounds with
    | zero =>
        simp [reached]
    | succ rounds inductionHypothesis =>
        have hroundsLe :
            rounds ≤ code.dartCount := by
          omega
        have hlower :=
          inductionHypothesis hroundsLe
        have hgrow :=
          Finset.card_lt_card
            (hstrict rounds hroundsLe)
        omega
  have hlower :=
    hcard code.dartCount (le_refl _)
  have hupper :
      (reached code.dartCount).card ≤
        code.dartCount := by
    simpa using
      Finset.card_le_univ
        (reached code.dartCount)
  omega

/-- The initial dart belongs to every positive-depth closure and, in
particular, to `reachableFrom`. -/
theorem start_mem_reachableFrom
    (code : MapCode)
    (start : Fin code.dartCount) :
    start ∈ code.reachableFrom start := by
  unfold reachableFrom
  have hmono :=
    (code.reachRound_mono).monotone_iterate_of_le_map
      (code.subset_reachRound {start})
  have hsubset :
      (code.reachRound^[0]) {start} ⊆
        (code.reachRound^[code.dartCount]) {start} :=
    hmono (Nat.zero_le _)
  exact hsubset (by simp)

/-- Membership after a fixed number of rounds yields a proof-side
reflexive-transitive component walk. -/
theorem mem_iterate_reachRound_reflTransGen
    (code : MapCode)
    (start : Fin code.dartCount) :
    ∀ rounds target,
      target ∈
          (code.reachRound^[rounds]) {start} →
        Relation.ReflTransGen code.ComponentStep
          start target := by
  intro rounds
  induction rounds with
  | zero =>
      intro target htarget
      simp only [Function.iterate_zero_apply,
        Finset.mem_singleton] at htarget
      subst target
      exact Relation.ReflTransGen.refl
  | succ rounds inductionHypothesis =>
      intro target htarget
      rw [Function.iterate_succ_apply'] at htarget
      simp only [reachRound, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton] at htarget
      rcases htarget with htarget |
          ⟨source, hsource, hstep⟩
      · exact inductionHypothesis target htarget
      · exact Relation.ReflTransGen.tail
          (inductionHypothesis source hsource)
          (hstep.elim
            (fun hrotation => Or.inl hrotation.symm)
            (fun hpairing => Or.inr hpairing.symm))

/-- A proof-side forward component walk belongs to the executable bounded
reachable set. -/
theorem reflTransGen_mem_reachableFrom
    (code : MapCode)
    {start target : Fin code.dartCount}
    (hwalk :
      Relation.ReflTransGen code.ComponentStep
        start target) :
    target ∈ code.reachableFrom start := by
  let reached :=
    code.reachableFrom start
  have hclosed :
      code.reachRound reached = reached := by
    exact code.reachRound_reachableFrom start
  induction hwalk with
  | refl =>
      exact code.start_mem_reachableFrom start
  | @tail source target _ hstep inductionHypothesis =>
      have hnext :
          target ∈ code.reachRound reached := by
        simp only [reachRound, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton]
        exact Or.inr
          ⟨source, inductionHypothesis,
            hstep.elim
              (fun hrotation => Or.inl hrotation.symm)
              (fun hpairing => Or.inr hpairing.symm)⟩
      rwa [hclosed] at hnext

/-- Executable bounded reachability is exactly the reflexive-transitive
closure of forward rotation/pairing steps. -/
theorem mem_reachableFrom_iff_reflTransGen
    (code : MapCode)
    (start target : Fin code.dartCount) :
    target ∈ code.reachableFrom start ↔
      Relation.ReflTransGen code.ComponentStep
        start target := by
  constructor
  · exact
      code.mem_iterate_reachRound_reflTransGen
        start code.dartCount target
  · exact code.reflTransGen_mem_reachableFrom

/-- Repeated forward vertex rotation is a proof-side component walk. -/
theorem rotation_iterate_reflTransGen
    (code : MapCode)
    (start : Fin code.dartCount) :
    ∀ rounds,
      Relation.ReflTransGen code.ComponentStep
        start ((code.rotation^[rounds]) start) := by
  intro rounds
  induction rounds with
  | zero =>
      exact Relation.ReflTransGen.refl
  | succ rounds inductionHypothesis =>
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail
        inductionHypothesis (Or.inl rfl)

/-- On a well-formed map, one forward rotation/pairing step can be
traversed backwards by a finite forward component walk. -/
theorem reverse_componentStep_reflTransGen
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    {source target : Fin code.dartCount}
    (hstep : code.ComponentStep source target) :
    Relation.ReflTransGen code.ComponentStep
      target source := by
  rcases hstep with hrotation | hpairing
  · let permutation :=
      code.rotationPermutation hwellFormed
    obtain
      ⟨period, hpositive, _hbounded, hperiod⟩ :=
        Permutation.exists_period permutation source
    have htablePeriod :
        (code.rotation^[period]) source =
          source := by
      rw [← Permutation.iterate_agree
        permutation code.rotation
        (fun dart => rfl) period source]
      exact hperiod
    have hend :
        (code.rotation^[period - 1]) target =
          source := by
      calc
        (code.rotation^[period - 1]) target =
            (code.rotation^[period - 1])
              (code.rotation source) := by
          rw [hrotation]
        _ = (code.rotation^[period]) source := by
          simpa only
            [show (period - 1).succ = period by
              omega] using
            (Function.iterate_succ_apply
              (f := code.rotation)
              (period - 1) source).symm
        _ = source := htablePeriod
    have hwalk :=
      code.rotation_iterate_reflTransGen
        target (period - 1)
    rwa [hend] at hwalk
  · have hreverse :
        code.pairing target = source := by
      calc
        code.pairing target =
            code.pairing
              (code.pairing source) := by
          rw [hpairing]
        _ = source := hwellFormed.2.1 source
    exact Relation.ReflTransGen.single
      (Or.inr hreverse)

/-- Forward component reachability is symmetric on a well-formed map. -/
theorem reflTransGen_componentStep_symm
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    {source target : Fin code.dartCount}
    (hwalk :
      Relation.ReflTransGen code.ComponentStep
        source target) :
    Relation.ReflTransGen code.ComponentStep
      target source := by
  induction hwalk with
  | refl =>
      exact Relation.ReflTransGen.refl
  | @tail middle target _ hstep inductionHypothesis =>
      exact
        (code.reverse_componentStep_reflTransGen
            hwellFormed hstep).trans
          inductionHypothesis

/-- On a well-formed map, the generated component equivalence is already
the forward reflexive-transitive closure. -/
theorem eqvGen_componentStep_iff_reflTransGen
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (source target : Fin code.dartCount) :
    Relation.EqvGen code.ComponentStep source target ↔
      Relation.ReflTransGen code.ComponentStep
        source target := by
  constructor
  · intro hequivalent
    induction hequivalent with
    | rel source target hstep =>
        exact Relation.ReflTransGen.single hstep
    | refl source =>
        exact Relation.ReflTransGen.refl
    | symm source target _ inductionHypothesis =>
        exact code.reflTransGen_componentStep_symm
          hwellFormed inductionHypothesis
    | trans first middle last _ _
        firstInduction secondInduction =>
        exact firstInduction.trans secondInduction
  · exact (Relation.EqvGen.reflTransGen_le_eqvGen
      code.ComponentStep) source target

/-- Executable bounded reachability is exactly membership in the generated
component equivalence relation of a well-formed map. -/
theorem mem_reachableFrom_iff_eqvGen
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (start target : Fin code.dartCount) :
    target ∈ code.reachableFrom start ↔
      Relation.EqvGen code.ComponentStep
        start target := by
  rw [code.mem_reachableFrom_iff_reflTransGen]
  exact
    (code.eqvGen_componentStep_iff_reflTransGen
      hwellFormed start target).symm

end Undec.Core.Holant.Source.MapCode
