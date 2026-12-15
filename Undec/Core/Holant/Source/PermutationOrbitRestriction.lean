module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Permutation orbits under an invariant restriction

If a predicate is invariant under a permutation, each orbit lies
entirely inside or outside it. The orbits of the subtype permutation
are exactly the original orbits lying inside the predicate. This is
the orbit-count bridge for applying Euler parity one graph component
at a time.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open scoped Classical

noncomputable section

variable {α : Type*}

/-- On a finite type, a predicate preserved by a permutation in the
forward direction is preserved in both directions. -/
theorem permutation_predicate_invariant_of_forward
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hforward : ∀ point, predicate point →
      predicate (permutation point)) :
    ∀ point, predicate (permutation point) ↔ predicate point := by
  classical
  let selected : Finset α := Finset.univ.filter predicate
  have hsubset : selected.image permutation ⊆ selected := by
    intro image himage
    obtain ⟨point, hpoint, rfl⟩ := Finset.mem_image.mp himage
    simp only [selected, Finset.mem_filter, Finset.mem_univ,
      true_and] at hpoint ⊢
    exact hforward point hpoint
  have heq : selected.image permutation = selected := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_image_of_injective _ permutation.injective]
  intro point
  constructor
  · intro hnext
    have hmem : permutation point ∈ selected := by
      simp [selected, hnext]
    rw [← heq] at hmem
    obtain ⟨previous, hprevious, hequal⟩ := Finset.mem_image.mp hmem
    have hsame : previous = point := permutation.injective hequal
    subst previous
    exact (Finset.mem_filter.mp hprevious).2
  · exact hforward point

/-- An invariant predicate has the same truth value at every point
of a permutation orbit. -/
theorem permutation_predicate_constant_on_orbit
    [Finite α]
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hinvariant : ∀ point,
      predicate (permutation point) ↔ predicate point)
    (first second : α)
    (hsame : permutation.SameCycle first second) :
    predicate first ↔ predicate second := by
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  have hpow (k : ℕ) :
      predicate ((permutation ^ k) first) ↔ predicate first := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hinvariant ((permutation ^ k) first)).trans ih
  exact (hpow n).symm.trans (by rw [hn])

/-- A predicate on points induces a predicate on orbits when it is
constant along each orbit. -/
def orbitProperty
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second)) :
    OrbitQuotient permutation → Prop :=
  Quotient.lift predicate (by
    intro first second hsame
    exact propext (hconstant first second hsame))

@[simp] theorem orbitProperty_mk
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second))
    (point : α) :
    orbitProperty permutation predicate hconstant ⟦point⟧ ↔
      predicate point :=
  Iff.rfl

/-- Restricting a permutation to an invariant predicate selects
precisely the full permutation orbits satisfying that predicate. -/
def orbitRestrictionEquiv
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hinvariant : ∀ point,
      predicate (permutation point) ↔ predicate point)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second)) :
    OrbitQuotient (permutation.subtypePerm hinvariant) ≃
      {orbit : OrbitQuotient permutation //
        orbitProperty permutation predicate hconstant orbit} where
  toFun := Quotient.lift
    (fun point : {point // predicate point} =>
      ⟨(⟦point.val⟧ : OrbitQuotient permutation), point.property⟩)
    (by
      intro first second hsame
      apply Subtype.ext
      apply Quotient.sound
      exact Equiv.Perm.sameCycle_subtypePerm.mp hsame)
  invFun := fun orbit =>
    ⟦(⟨Quotient.out orbit.val, by
      have h := orbit.property
      rw [← Quotient.out_eq orbit.val] at h
      exact h⟩ : {point // predicate point})⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro point
    apply Quotient.sound
    apply Equiv.Perm.sameCycle_subtypePerm.mpr
    exact Quotient.exact (Quotient.out_eq
      (⟦point.val⟧ : OrbitQuotient permutation))
  right_inv := by
    rintro ⟨orbit, horbit⟩
    apply Subtype.ext
    exact Quotient.out_eq orbit

/-- Orbit count on an invariant subset is the number of selected
orbits of the original permutation. -/
theorem orbitCount_subtypePerm_eq_card_selectedOrbits
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hinvariant : ∀ point,
      predicate (permutation point) ↔ predicate point)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second)) :
    orbitCount (permutation.subtypePerm hinvariant) =
      Fintype.card {orbit : OrbitQuotient permutation //
        orbitProperty permutation predicate hconstant orbit} := by
  classical
  rw [← card_orbitQuotient]
  rw [Nat.card_congr
    (orbitRestrictionEquiv permutation predicate hinvariant hconstant)]
  exact Nat.card_eq_fintype_card

/-- The orbits of a finite permutation partition between any invariant
predicate and its complement. -/
theorem orbitCount_eq_restriction_add_complement
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hinvariant : ∀ point,
      predicate (permutation point) ↔ predicate point)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second)) :
    orbitCount permutation =
      orbitCount (permutation.subtypePerm hinvariant) +
        orbitCount (permutation.subtypePerm
          (fun point => not_congr (hinvariant point)) :
            Equiv.Perm {point // ¬predicate point}) := by
  classical
  let selected : OrbitQuotient permutation → Prop :=
    orbitProperty permutation predicate hconstant
  have hcomplementConstant (first second : α)
      (hsame : permutation.SameCycle first second) :
      (¬predicate first) ↔ (¬predicate second) :=
    not_congr (hconstant first second hsame)
  have hcomplement (orbit : OrbitQuotient permutation) :
      orbitProperty permutation (fun point => ¬predicate point)
        hcomplementConstant orbit ↔ ¬selected orbit := by
    refine Quotient.inductionOn orbit ?_
    intro point
    rfl
  let complementEquiv :
      {orbit : OrbitQuotient permutation //
        orbitProperty permutation (fun point => ¬predicate point)
          hcomplementConstant orbit} ≃
      {orbit : OrbitQuotient permutation // ¬selected orbit} := {
    toFun orbit := ⟨orbit.val,
      (hcomplement orbit.val).mp orbit.property⟩
    invFun orbit := ⟨orbit.val,
      (hcomplement orbit.val).mpr orbit.property⟩
    left_inv := by intro orbit; exact Subtype.ext rfl
    right_inv := by intro orbit; exact Subtype.ext rfl
  }
  let insideEquiv := orbitRestrictionEquiv permutation predicate
    hinvariant hconstant
  let outsideEquiv :=
    (orbitRestrictionEquiv permutation
      (fun point => ¬predicate point)
      (fun point => not_congr (hinvariant point))
      hcomplementConstant).trans complementEquiv
  let partitionEquiv : OrbitQuotient permutation ≃
      {orbit : OrbitQuotient permutation // selected orbit} ⊕
        {orbit : OrbitQuotient permutation // ¬selected orbit} := {
    toFun orbit := if h : selected orbit then Sum.inl ⟨orbit, h⟩
      else Sum.inr ⟨orbit, h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by
      intro orbit
      by_cases h : selected orbit <;> simp [h]
    right_inv := by
      intro orbit
      cases orbit with
      | inl orbit => simp [orbit.property]
      | inr orbit => simp [orbit.property]
  }
  have hinside :
      orbitCount (permutation.subtypePerm hinvariant) =
        Nat.card {orbit : OrbitQuotient permutation //
          selected orbit} :=
    (card_orbitQuotient _).symm.trans (Nat.card_congr insideEquiv)
  have houtside :
      orbitCount (permutation.subtypePerm
        (fun point => not_congr (hinvariant point)) :
          Equiv.Perm {point // ¬predicate point}) =
        Nat.card {orbit : OrbitQuotient permutation //
          ¬selected orbit} :=
    (card_orbitQuotient _).symm.trans (Nat.card_congr outsideEquiv)
  calc
    orbitCount permutation = Nat.card (OrbitQuotient permutation) :=
      (card_orbitQuotient permutation).symm
    _ = Nat.card ({orbit : OrbitQuotient permutation //
          selected orbit} ⊕
        {orbit : OrbitQuotient permutation // ¬selected orbit}) :=
      Nat.card_congr partitionEquiv
    _ = Nat.card {orbit : OrbitQuotient permutation // selected orbit} +
        Nat.card {orbit : OrbitQuotient permutation // ¬selected orbit} :=
      Nat.card_sum
    _ = _ := by rw [← hinside, ← houtside]

/-- The same partition stated in terms of quotient cardinalities. This
form is independent of the chosen `Fintype` instances on subtypes. -/
theorem orbitQuotient_card_partition
    [Finite α]
    (permutation : Equiv.Perm α) (predicate : α → Prop)
    (hinvariant : ∀ point,
      predicate (permutation point) ↔ predicate point)
    (hconstant : ∀ first second,
      permutation.SameCycle first second →
        (predicate first ↔ predicate second)) :
    Nat.card (OrbitQuotient permutation) =
      Nat.card (OrbitQuotient (permutation.subtypePerm hinvariant)) +
        Nat.card (OrbitQuotient (permutation.subtypePerm
          (fun point => not_congr (hinvariant point)) :
            Equiv.Perm {point // ¬predicate point})) := by
  classical
  let selected : OrbitQuotient permutation → Prop :=
    orbitProperty permutation predicate hconstant
  have hcomplementConstant (first second : α)
      (hsame : permutation.SameCycle first second) :
      (¬predicate first) ↔ (¬predicate second) :=
    not_congr (hconstant first second hsame)
  have hcomplement (orbit : OrbitQuotient permutation) :
      orbitProperty permutation (fun point => ¬predicate point)
        hcomplementConstant orbit ↔ ¬selected orbit := by
    refine Quotient.inductionOn orbit ?_
    intro point
    rfl
  let complementEquiv :
      {orbit : OrbitQuotient permutation //
        orbitProperty permutation (fun point => ¬predicate point)
          hcomplementConstant orbit} ≃
      {orbit : OrbitQuotient permutation // ¬selected orbit} := {
    toFun orbit := ⟨orbit.val,
      (hcomplement orbit.val).mp orbit.property⟩
    invFun orbit := ⟨orbit.val,
      (hcomplement orbit.val).mpr orbit.property⟩
    left_inv := by intro orbit; exact Subtype.ext rfl
    right_inv := by intro orbit; exact Subtype.ext rfl
  }
  let partitionEquiv : OrbitQuotient permutation ≃
      {orbit : OrbitQuotient permutation // selected orbit} ⊕
        {orbit : OrbitQuotient permutation // ¬selected orbit} := {
    toFun orbit := if h : selected orbit then Sum.inl ⟨orbit, h⟩
      else Sum.inr ⟨orbit, h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by
      intro orbit
      by_cases h : selected orbit <;> simp [h]
    right_inv := by
      intro orbit
      cases orbit with
      | inl orbit => simp [orbit.property]
      | inr orbit => simp [orbit.property]
  }
  let insideEquiv := orbitRestrictionEquiv permutation predicate
    hinvariant hconstant
  let outsideEquiv :=
    (orbitRestrictionEquiv permutation
      (fun point => ¬predicate point)
      (fun point => not_congr (hinvariant point))
      hcomplementConstant).trans complementEquiv
  calc
    Nat.card (OrbitQuotient permutation) =
        Nat.card ({orbit : OrbitQuotient permutation //
            selected orbit} ⊕
          {orbit : OrbitQuotient permutation // ¬selected orbit}) :=
      Nat.card_congr partitionEquiv
    _ = Nat.card {orbit : OrbitQuotient permutation // selected orbit} +
        Nat.card {orbit : OrbitQuotient permutation //
          ¬selected orbit} := Nat.card_sum
    _ = Nat.card (OrbitQuotient
          (permutation.subtypePerm hinvariant)) +
        Nat.card (OrbitQuotient (permutation.subtypePerm
          (fun point => not_congr (hinvariant point)) :
            Equiv.Perm {point // ¬predicate point})) := by
      rw [Nat.card_congr insideEquiv,
        Nat.card_congr outsideEquiv]

end
end Undec.Core.Holant.Source.Permutation
