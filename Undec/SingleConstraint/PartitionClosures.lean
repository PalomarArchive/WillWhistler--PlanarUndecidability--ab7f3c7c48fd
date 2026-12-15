module

public import Undec.SingleConstraint.ThreeInvariant

/-! Inverting coincidence indicators into contractions with equality constraints. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

variable {J D : Type} [Fintype J] [Fintype D]

/-- A state satisfies an equality relation when it identifies every listed pair of ports. -/
def SatisfiesEqualities (equalities : Finset (J × J)) (state : J → D) : Prop :=
  ∀ pair ∈ equalities, state pair.1 = state pair.2

private def satisfiesInequalities (inequalities : Finset (J × J)) (state : J → D) : Prop :=
  ∀ pair ∈ inequalities, state pair.1 ≠ state pair.2

/-- A sum over states subject to an equality relation on the ports. -/
noncomputable def equalityContraction (weight : (J → D) → Qbar) (equalities : Finset (J × J)) : Qbar :=
  ∑ state, if SatisfiesEqualities equalities state then weight state else 0

/-- The span of equality contractions as functions of the entire weight table. -/
noncomputable def equalityContractionSpan (J D : Type) [Fintype J] [Fintype D] :
    Submodule Qbar (((J → D) → Qbar) → Qbar) :=
  Submodule.span Qbar (Set.range (fun equalities (weight : (J → D) → Qbar) =>
    equalityContraction weight equalities))

omit [Fintype J] [Fintype D] in
private theorem equalities_insert (equalities : Finset (J × J)) (pair : J × J) (state : J → D) :
    SatisfiesEqualities (insert pair equalities) state ↔
      state pair.1 = state pair.2 ∧ SatisfiesEqualities equalities state := by
  simp [SatisfiesEqualities]

omit [Fintype J] [Fintype D] in
private theorem inequalities_insert (inequalities : Finset (J × J)) (pair : J × J) (state : J → D) :
    satisfiesInequalities (insert pair inequalities) state ↔
      state pair.1 ≠ state pair.2 ∧ satisfiesInequalities inequalities state := by
  simp [satisfiesInequalities]

private theorem exactConstraints_sub (weight : (J → D) → Qbar)
    (inequalities equalities : Finset (J × J)) (pair : J × J) :
    (∑ state, if SatisfiesEqualities equalities state ∧
        satisfiesInequalities (insert pair inequalities) state then weight state else 0) =
      (∑ state, if SatisfiesEqualities equalities state ∧ satisfiesInequalities inequalities state
        then weight state else 0) -
      (∑ state, if SatisfiesEqualities (insert pair equalities) state ∧ satisfiesInequalities inequalities state
        then weight state else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro state _
  rw [equalities_insert, inequalities_insert]
  by_cases a : state pair.1 = state pair.2 <;> by_cases b : SatisfiesEqualities equalities state <;>
    simp [a, b]

private theorem exactConstraints_zero (weight : (J → D) → Qbar)
    (zero : ∀ equalities, equalityContraction weight equalities = 0)
    (inequalities : Finset (J × J)) (equalities : Finset (J × J)) :
    (∑ state, if SatisfiesEqualities equalities state ∧ satisfiesInequalities inequalities state
      then weight state else 0) = 0 := by
  induction inequalities using Finset.induction_on generalizing equalities with
  | empty => simpa [satisfiesInequalities, equalityContraction] using zero equalities
  | insert pair inequalities _ ih =>
      rw [exactConstraints_sub, ih, ih, sub_zero]

private theorem exactConstraints_mem_span (inequalities equalities : Finset (J × J)) :
    (fun weight : (J → D) → Qbar => ∑ state,
      if SatisfiesEqualities equalities state ∧ satisfiesInequalities inequalities state then weight state else 0) ∈
      equalityContractionSpan J D := by
  induction inequalities using Finset.induction_on generalizing equalities with
  | empty =>
      simpa [satisfiesInequalities, equalityContraction, equalityContractionSpan] using
        (Submodule.subset_span (s := Set.range (fun E (weight : (J → D) → Qbar) =>
          equalityContraction weight E)) ⟨equalities, rfl⟩)
  | insert pair inequalities _ ih =>
      have split : (fun weight : (J → D) → Qbar => ∑ state,
        if SatisfiesEqualities equalities state ∧ satisfiesInequalities (insert pair inequalities) state
          then weight state else 0) =
          (fun weight => ∑ state, if SatisfiesEqualities equalities state ∧ satisfiesInequalities inequalities state
            then weight state else 0) -
          (fun weight => ∑ state, if SatisfiesEqualities (insert pair equalities) state ∧
            satisfiesInequalities inequalities state then weight state else 0) :=
        funext fun weight => exactConstraints_sub weight inequalities equalities pair
      rw [split]
      exact Submodule.sub_mem _ (ih _) (ih _)

private def coincide (x y : J → D) : Prop := ∀ i j, x i = x j ↔ y i = y j

omit [Fintype D] in
private theorem pattern_conditions (pattern : J → D) :
    ∃ equalities inequalities : Finset (J × J), ∀ state : J → D,
      coincide pattern state ↔ SatisfiesEqualities equalities state ∧ satisfiesInequalities inequalities state := by
  let eqs := (Finset.univ : Finset (J × J)).filter (fun pair => pattern pair.1 = pattern pair.2)
  let neqs := (Finset.univ : Finset (J × J)).filter (fun pair => pattern pair.1 ≠ pattern pair.2)
  refine ⟨eqs, neqs, fun state => ⟨?_, ?_⟩⟩
  · intro patternEq
    refine ⟨fun p hp => (patternEq p.1 p.2).mp (Finset.mem_filter.mp hp).2, fun p hp => ?_⟩
    exact fun same => (Finset.mem_filter.mp hp).2 ((patternEq p.1 p.2).mpr same)
  · rintro ⟨yes, no⟩ i j
    exact ⟨fun same => yes (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩),
      fun same => by
        by_contra apart
        exact no (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, apart⟩) same⟩

private theorem exactPattern_zero (weight : (J → D) → Qbar)
    (zero : ∀ equalities, equalityContraction weight equalities = 0) (pattern : J → D) :
    (∑ state, if coincide pattern state then weight state else 0) = 0 := by
  obtain ⟨eqs, neqs, coincide_iff⟩ := pattern_conditions pattern
  simpa only [← coincide_iff] using exactConstraints_zero weight zero neqs eqs

variable [DecidableEq D]

private theorem permutation_of_coincide (x y : J → D) (pattern : coincide x y) :
    ∃ permutation : Equiv.Perm D, permutation ∘ x = y := by
  let pick (a : Set.range x) := Classical.choose a.property
  have picked (a : Set.range x) : x (pick a) = a.val := Classical.choose_spec a.property
  let into (a : Set.range x) : Set.range y := ⟨y (pick a), ⟨pick a, rfl⟩⟩
  have into_x (j : J) : (into ⟨x j, ⟨j, rfl⟩⟩).val = y j :=
    (pattern _ _).mp (picked _)
  have bijective : Function.Bijective into := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact (picked a).symm.trans (((pattern _ _).mpr (congrArg Subtype.val hab)).trans (picked b))
    · intro b
      obtain ⟨j, hj⟩ := b.property
      exact ⟨⟨x j, ⟨j, rfl⟩⟩, Subtype.ext ((into_x j).trans hj)⟩
  let seen := Equiv.ofBijective into bijective
  have card : Fintype.card (Set.range x) = Fintype.card (Set.range y) := Fintype.card_congr seen
  have unseenCard : Fintype.card {d : D // d ∉ Set.range x} = Fintype.card {d : D // d ∉ Set.range y} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, card]
  let unseen := Fintype.equivOfCardEq unseenCard
  refine ⟨Equiv.subtypeCongr seen unseen, funext fun i => ?_⟩
  have atX : x i ∈ Set.range x := ⟨i, rfl⟩
  simpa [Equiv.subtypeCongr, atX, seen] using into_x i

omit [Fintype J] [Fintype D] [DecidableEq D] in
private theorem coincide_of_permutation (x : J → D) (p : Equiv.Perm D) : coincide x (p ∘ x) := by
  intro i j
  exact p.injective.eq_iff.symm

private noncomputable def transportFibre {x y : J → D} (p : Equiv.Perm D) (hp : p ∘ x = y) :
    {g : Equiv.Perm D // g ∘ x = x} ≃ {g : Equiv.Perm D // g ∘ x = y} :=
  (Equiv.mulLeft p).subtypeEquiv fun g => by
    change g ∘ x = x ↔ (p * g) ∘ x = y
    rw [← hp]
    constructor
    · intro h
      exact congrArg (p ∘ ·) h
    · intro h
      exact funext fun i => p.injective (congrFun h i)

private theorem orbitSum_exactPattern (weight : (J → D) → Qbar) (pattern : J → D) :
    (∑ p : Equiv.Perm D, weight (p ∘ pattern)) =
      (Fintype.card {p : Equiv.Perm D // p ∘ pattern = pattern} : Qbar) *
        ∑ state, if coincide pattern state then weight state else 0 := by
  let fibre (state : J → D) := {p : Equiv.Perm D // p ∘ pattern = state}
  let grouped : (Equiv.Perm D) ≃ (Σ state, fibre state) :=
    ⟨fun p => ⟨p ∘ pattern, ⟨p, rfl⟩⟩, fun q => q.2.val, fun _ => rfl,
      fun ⟨_, ⟨_, h⟩⟩ => by cases h; rfl⟩
  calc
    _ = ∑ pair : Σ state : J → D, fibre state, weight pair.1 :=
      Equiv.sum_comp grouped (fun pair => weight pair.1)
    _ = ∑ state : J → D, ∑ _ : fibre state, weight state :=
      Fintype.sum_sigma (fun pair : Σ state : J → D, fibre state => weight pair.1)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro state _
      by_cases same : coincide pattern state
      · obtain ⟨p, hp⟩ := permutation_of_coincide pattern state same
        have hcard : Fintype.card (fibre pattern) = Fintype.card (fibre state) :=
          Fintype.card_congr (transportFibre p hp)
        simp only [ite_eq_left same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard, fibre]
      · let _ : IsEmpty (fibre state) := ⟨fun p => same (p.property ▸ coincide_of_permutation pattern p.val)⟩
        simp [ite_eq_right same]

/-- An orbit sum is a fixed linear combination of equality contractions.
The coefficients work for every weight table. -/
theorem orbitSum_mem_equalityContractionSpan (pattern : J → D) :
    (fun weight : (J → D) → Qbar => ∑ p : Equiv.Perm D, weight (p ∘ pattern)) ∈
      equalityContractionSpan J D := by
  obtain ⟨eqs, neqs, coincide_iff⟩ := pattern_conditions pattern
  have stable : (fun weight : (J → D) → Qbar =>
      ∑ state, if coincide pattern state then weight state else 0) ∈ equalityContractionSpan J D := by
    simpa only [← coincide_iff] using exactConstraints_mem_span (D := D) neqs eqs
  have weighted := (equalityContractionSpan J D).smul_mem
    (Fintype.card {p : Equiv.Perm D // p ∘ pattern = pattern} : Qbar) stable
  convert weighted using 1
  funext weight
  exact orbitSum_exactPattern weight pattern

/-- Some equality contraction is nonzero if an orbit sum is nonzero. -/
theorem exists_nonzero_equalityContraction (weight : (J → D) → Qbar) (pattern : J → D)
    (nonzero : (∑ p : Equiv.Perm D, weight (p ∘ pattern)) ≠ 0) :
    ∃ equalities : Finset (J × J), equalityContraction weight equalities ≠ 0 := by
  by_contra! zero
  rw [orbitSum_exactPattern, exactPattern_zero weight zero, mul_zero] at nonzero
  exact nonzero rfl

/-- On three values, some closure of one, two, or three copies has nonzero value. Its appearance
as an equality relation on all ports leaves the placement of the variables unrestricted. -/
theorem exists_nonzero_threeColourClosure (F : Signature Qbar 3) (nonzero : F.table ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      ∃ equalities : Finset ((Fin k × Fin F.arity) × (Fin k × Fin F.arity)),
        equalityContraction (fun state : (Fin k × Fin F.arity) → Fin 3 =>
          ∏ i, F.table (fun j => state (i, j))) equalities ≠ 0 := by
  obtain ⟨k, hpos, hbound, entries, horbit⟩ := exists_nonzero_threeColourOrbitMonomial F.table nonzero
  let pattern (port : Fin k × Fin F.arity) := entries port.1 port.2
  refine ⟨k, hpos, hbound, exists_nonzero_equalityContraction _ pattern ?_⟩
  simpa only [threeColourOrbitMonomial, pattern, Function.comp_def] using horbit

/-- The equality-contraction certificate, indexed by the dependent list of all vertex ports. -/
theorem exists_nonzero_threeColourClosure_sigma (F : Signature Qbar 3) (nonzero : F.table ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      ∃ equalities : Finset ((Σ _ : Fin k, Fin F.arity) × (Σ _ : Fin k, Fin F.arity)),
        equalityContraction (fun state : (Σ _ : Fin k, Fin F.arity) → Fin 3 =>
          ∏ i, F.table (fun j => state ⟨i, j⟩)) equalities ≠ 0 := by
  obtain ⟨k, hpos, hbound, entries, horbit⟩ := exists_nonzero_threeColourOrbitMonomial F.table nonzero
  let pattern (port : Σ _ : Fin k, Fin F.arity) := entries port.1 port.2
  refine ⟨k, hpos, hbound, exists_nonzero_equalityContraction _ pattern ?_⟩
  simpa only [threeColourOrbitMonomial, pattern, Function.comp_def] using horbit

end Undec.SingleConstraint
