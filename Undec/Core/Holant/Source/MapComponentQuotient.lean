module

public import Undec.Core.Holant.Source.MapComponentReachability
public import Undec.Core.Holant.Source.MapIsomorphismComponents

/-!
# Component quotients and executable component counting

This module gives finite map components their proof-side quotient and proves
that its cardinality is exactly the existing executable count of
least-numbered bounded-reachability representatives.  It then transports
that quotient across explicit map isomorphisms and derives invariance of
component count, total genus, and componentwise planarity.

The numerical-minimum argument is factored through a generic finite-setoid
lemma.  Thus a reviewer can inspect separately:

1. finite equivalence classes have one least representative;
2. executable reachability is the generated map-component equivalence;
3. a map isomorphism transports the generated equivalence;
4. Euler and component counts assemble to total-genus invariance.

No diagram substitution or face-splicing theorem is imported or stated.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace FiniteSetoid

variable {count : ℕ}

/-- A finite element is the least element of its setoid class. -/
def IsMinimum (relation : Setoid (Fin count))
    (element : Fin count) : Prop :=
  ∀ other, relation.r element other →
    element ≤ other

/-- The finite set of elements related to a fixed element. -/
noncomputable def classMembers
    (relation : Setoid (Fin count))
    (element : Fin count) :
    Finset (Fin count) := by
  classical
  exact Finset.univ.filter
    (fun other => relation.r element other)

/-- Every finite setoid class is nonempty. -/
theorem classMembers_nonempty
    (relation : Setoid (Fin count))
    (element : Fin count) :
    (classMembers relation element).Nonempty := by
  classical
  exact
    ⟨element, by
      simp [classMembers]⟩

/-- The least element of a finite setoid class. -/
noncomputable def classMinimum
    (relation : Setoid (Fin count))
    (element : Fin count) :
    Fin count :=
  (classMembers relation element).min'
    (classMembers_nonempty relation element)

/-- The chosen class minimum belongs to the original class. -/
theorem related_classMinimum
    (relation : Setoid (Fin count))
    (element : Fin count) :
    relation.r element
      (classMinimum relation element) := by
  classical
  have hmember :=
    Finset.min'_mem
      (classMembers relation element)
      (classMembers_nonempty relation element)
  simpa [classMembers, classMinimum] using hmember

/-- The chosen class minimum is below every member of the class. -/
theorem classMinimum_le
    (relation : Setoid (Fin count))
    (element other : Fin count)
    (hrelated : relation.r element other) :
    classMinimum relation element ≤ other := by
  classical
  apply Finset.min'_le
  simp [classMembers, hrelated]

/-- Related elements have the same chosen class minimum. -/
theorem classMinimum_eq_of_related
    (relation : Setoid (Fin count))
    {first second : Fin count}
    (hrelated : relation.r first second) :
    classMinimum relation first =
      classMinimum relation second := by
  apply le_antisymm
  · apply classMinimum_le relation first
    exact relation.trans hrelated
      (related_classMinimum relation second)
  · apply classMinimum_le relation second
    exact relation.trans (relation.symm hrelated)
      (related_classMinimum relation first)

/-- The chosen representative is indeed least in its class. -/
theorem classMinimum_isMinimum
    (relation : Setoid (Fin count))
    (element : Fin count) :
    IsMinimum relation
      (classMinimum relation element) := by
  intro other hrelated
  apply classMinimum_le relation element
  exact relation.trans
    (related_classMinimum relation element)
    hrelated

/-- Choosing the minimum of a class already represented by its minimum
returns that representative. -/
theorem classMinimum_eq_of_isMinimum
    (relation : Setoid (Fin count))
    {element : Fin count}
    (hminimum : IsMinimum relation element) :
    classMinimum relation element = element := by
  apply le_antisymm
  · exact classMinimum_le relation element element
      (relation.refl element)
  · exact hminimum _
      (related_classMinimum relation element)

/-- Least class representatives are equivalent to setoid quotient
classes. -/
noncomputable def minimumEquivQuotient
    (relation : Setoid (Fin count)) :
    { element : Fin count //
        IsMinimum relation element } ≃
      Quotient relation where
  toFun element :=
    Quotient.mk relation element.val
  invFun :=
    Quotient.lift
      (fun element =>
        ⟨classMinimum relation element,
          classMinimum_isMinimum relation element⟩)
      (by
        intro first second hrelated
        apply Subtype.ext
        exact classMinimum_eq_of_related
          relation hrelated)
  left_inv := by
    intro element
    apply Subtype.ext
    exact classMinimum_eq_of_isMinimum
      relation element.property
  right_inv := by
    intro quotient
    obtain ⟨element, rfl⟩ :=
      Quotient.exists_rep quotient
    apply Quotient.sound
    exact relation.symm
      (related_classMinimum relation element)

open scoped Classical in
/-- The number of least representatives equals the quotient cardinality. -/
theorem card_minima_eq_natCard_quotient
    (relation : Setoid (Fin count)) :
    ((Finset.univ : Finset (Fin count)).filter
        (IsMinimum relation)).card =
      Nat.card (Quotient relation) := by
  classical
  have hsubtype :
      Fintype.card
          { element : Fin count //
            IsMinimum relation element } =
        ((Finset.univ : Finset (Fin count)).filter
          (IsMinimum relation)).card := by
    apply Fintype.card_of_subtype
    intro element
    simp
  calc
    ((Finset.univ : Finset (Fin count)).filter
        (IsMinimum relation)).card =
        Nat.card
          { element : Fin count //
            IsMinimum relation element } := by
      rw [Nat.card_eq_fintype_card, hsubtype]
    _ = Nat.card (Quotient relation) :=
      Nat.card_congr
        (minimumEquivQuotient relation)

end FiniteSetoid

namespace MapCode

/-- The proof-side quotient of darts by generated rotation/pairing
components. -/
abbrev ComponentQuotient (code : MapCode) :=
  Quotient
    (Relation.EqvGen.setoid code.ComponentStep)

/-- The executable least-representative predicate is exactly the generic
least-class predicate for the proof-side component setoid. -/
theorem isComponentMinimum_iff_isMinimum
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.IsComponentMinimum dart ↔
      FiniteSetoid.IsMinimum
        (Relation.EqvGen.setoid
          code.ComponentStep)
        dart := by
  unfold IsComponentMinimum
    FiniteSetoid.IsMinimum
  constructor
  · intro hminimum target hrelated
    exact hminimum target
      ((code.mem_reachableFrom_iff_eqvGen
        hwellFormed dart target).mpr hrelated)
  · intro hminimum target hreachable
    exact hminimum target
      ((code.mem_reachableFrom_iff_eqvGen
        hwellFormed dart target).mp hreachable)

/-- The executable component count is the cardinality of the proof-side
component quotient. -/
theorem componentCount_eq_natCard_componentQuotient
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.componentCount =
      Nat.card code.ComponentQuotient := by
  classical
  unfold componentCount
  calc
    ((Finset.univ :
          Finset (Fin code.dartCount)).filter
        code.IsComponentMinimum).card =
        ((Finset.univ :
            Finset (Fin code.dartCount)).filter
          (FiniteSetoid.IsMinimum
            (Relation.EqvGen.setoid
              code.ComponentStep))).card := by
      congr 1
      ext dart
      simp only [Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact code.isComponentMinimum_iff_isMinimum
        hwellFormed dart
    _ = Nat.card code.ComponentQuotient :=
      FiniteSetoid.card_minima_eq_natCard_quotient
        (Relation.EqvGen.setoid
          code.ComponentStep)

namespace Isomorphism

/-- An explicit map isomorphism transports one elementary component step
in either direction. -/
theorem componentStep_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (source target : Fin first.dartCount) :
    first.ComponentStep source target ↔
      second.ComponentStep
        (isomorphism.dartEquiv source)
        (isomorphism.dartEquiv target) := by
  constructor
  · rintro (hrotation | hpairing)
    · left
      calc
        second.rotation
            (isomorphism.dartEquiv source) =
            isomorphism.dartEquiv
              (first.rotation source) :=
          (isomorphism.rotation_commutes
            source).symm
        _ = isomorphism.dartEquiv target := by
          rw [hrotation]
    · right
      calc
        second.pairing
            (isomorphism.dartEquiv source) =
            isomorphism.dartEquiv
              (first.pairing source) :=
          (isomorphism.pairing_commutes
            source).symm
        _ = isomorphism.dartEquiv target := by
          rw [hpairing]
  · rintro (hrotation | hpairing)
    · left
      apply isomorphism.dartEquiv.injective
      calc
        isomorphism.dartEquiv
            (first.rotation source) =
            second.rotation
              (isomorphism.dartEquiv source) :=
          isomorphism.rotation_commutes source
        _ = isomorphism.dartEquiv target :=
          hrotation
    · right
      apply isomorphism.dartEquiv.injective
      calc
        isomorphism.dartEquiv
            (first.pairing source) =
            second.pairing
              (isomorphism.dartEquiv source) :=
          isomorphism.pairing_commutes source
        _ = isomorphism.dartEquiv target :=
          hpairing

/-- A map isomorphism transports the generated component equivalence
forward. -/
theorem eqvGen_componentStep
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    {source target : Fin first.dartCount}
    (hrelated :
      Relation.EqvGen first.ComponentStep
        source target) :
    Relation.EqvGen second.ComponentStep
      (isomorphism.dartEquiv source)
      (isomorphism.dartEquiv target) := by
  induction hrelated with
  | rel source target hstep =>
      exact Relation.EqvGen.rel _ _
        ((isomorphism.componentStep_iff
          source target).mp hstep)
  | refl source =>
      exact Relation.EqvGen.refl _
  | symm source target _ inductionHypothesis =>
      exact Relation.EqvGen.symm _ _
        inductionHypothesis
  | trans first middle last _ _
      firstInduction secondInduction =>
      exact Relation.EqvGen.trans _ _ _
        firstInduction secondInduction

/-- A map isomorphism transports the generated component equivalence
exactly. -/
theorem eqvGen_componentStep_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (source target : Fin first.dartCount) :
    Relation.EqvGen first.ComponentStep
        source target ↔
      Relation.EqvGen second.ComponentStep
        (isomorphism.dartEquiv source)
        (isomorphism.dartEquiv target) := by
  constructor
  · exact isomorphism.eqvGen_componentStep
  · intro hrelated
    have hback :=
      isomorphism.symm.eqvGen_componentStep
        hrelated
    change
      Relation.EqvGen first.ComponentStep
        (isomorphism.dartEquiv.symm
          (isomorphism.dartEquiv source))
        (isomorphism.dartEquiv.symm
          (isomorphism.dartEquiv target))
        at hback
    simpa using hback

/-- An explicit map isomorphism induces an equivalence of proof-side
component quotients. -/
noncomputable def componentQuotientEquiv
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.ComponentQuotient ≃
      second.ComponentQuotient :=
  Quotient.congr isomorphism.dartEquiv
    (fun source target =>
      isomorphism.eqvGen_componentStep_iff
        source target)

/-- Isomorphic well-formed maps have the same executable component count. -/
theorem componentCount_eq
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    first.componentCount =
      second.componentCount := by
  rw [first.componentCount_eq_natCard_componentQuotient
      hfirst,
    second.componentCount_eq_natCard_componentQuotient
      hsecond]
  exact Nat.card_congr
    isomorphism.componentQuotientEquiv

/-- Componentwise total genus transports forward across a map
isomorphism. -/
theorem hasTotalGenus
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    {totalGenus : ℕ}
    (hgenus : first.HasTotalGenus totalGenus) :
    second.HasTotalGenus totalGenus := by
  rcases hgenus with ⟨hfirst, heuler⟩
  have hsecond := isomorphism.wellFormed hfirst
  refine ⟨hsecond, ?_⟩
  rw [← isomorphism.eulerCharacteristic_eq
      hfirst hsecond,
    ← isomorphism.componentCount_eq
      hfirst hsecond]
  exact heuler

/-- Componentwise total genus is invariant under map isomorphism. -/
theorem hasTotalGenus_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (totalGenus : ℕ) :
    first.HasTotalGenus totalGenus ↔
      second.HasTotalGenus totalGenus :=
  ⟨isomorphism.hasTotalGenus,
    isomorphism.symm.hasTotalGenus⟩

/-- Componentwise planarity is invariant under map isomorphism. -/
theorem isPlanar_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.IsPlanar ↔ second.IsPlanar := by
  rw [first.isPlanar_iff_hasTotalGenus_zero,
    second.isPlanar_iff_hasTotalGenus_zero]
  exact isomorphism.hasTotalGenus_iff 0

end Isomorphism

end MapCode

end Undec.Core.Holant.Source
