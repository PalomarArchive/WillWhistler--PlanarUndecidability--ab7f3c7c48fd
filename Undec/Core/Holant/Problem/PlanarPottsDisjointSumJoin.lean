module

public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin

/-!
# Colouring law for attaching two plane maps at one vertex

Numbered disjoint union separates the colour tables.  The first
cross-component vertex join has factor one: it keeps exactly those two
proper colourings whose selected vertices agree in colour.  This is the
local accounting law needed when a standalone clause cell is attached
to an ambient plane map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Split a colour table on the numbered disjoint dart intervals. -/
def disjointSumColourEquiv (left right : MapCode) (β : Type*) :
    (Fin (left.dartCount + right.dartCount) → β) ≃
      (Fin left.dartCount → β) × (Fin right.dartCount → β) where
  toFun colour :=
    (fun dart => colour (finSumFinEquiv (Sum.inl dart)),
      fun dart => colour (finSumFinEquiv (Sum.inr dart)))
  invFun pair := fun dart =>
    (finSumFinEquiv.symm dart).elim pair.1 pair.2
  left_inv colour := by
    funext dart
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point <;> simp
  right_inv pair := by
    apply Prod.ext <;> funext dart <;> simp

@[simp] theorem disjointSumColourEquiv_symm_apply_left
    (left right : MapCode) (β : Type*)
    (pair : (Fin left.dartCount → β) × (Fin right.dartCount → β))
    (dart : Fin left.dartCount) :
    ((disjointSumColourEquiv left right β).symm pair)
        (finSumFinEquiv (Sum.inl dart)) = pair.1 dart := by
  simp [disjointSumColourEquiv]

@[simp] theorem disjointSumColourEquiv_symm_apply_right
    (left right : MapCode) (β : Type*)
    (pair : (Fin left.dartCount → β) × (Fin right.dartCount → β))
    (dart : Fin right.dartCount) :
    ((disjointSumColourEquiv left right β).symm pair)
        (finSumFinEquiv (Sum.inr dart)) = pair.2 dart := by
  simp [disjointSumColourEquiv]

/-- A disjoint map colouring is precisely a pair of old proper
colourings. No count factor appears at this stage. -/
theorem properThreeColouring_disjointSum_iff
    (left right : MapCode)
    (colour : Fin (left.dartCount + right.dartCount) → Fin 3) :
    ProperThreeColouring (left.disjointSum right) colour ↔
      ProperThreeColouring left
          (disjointSumColourEquiv left right (Fin 3) colour).1 ∧
        ProperThreeColouring right
          (disjointSumColourEquiv left right (Fin 3) colour).2 := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · constructor
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inl (left.rotation dart))) =
            colour (finSumFinEquiv (Sum.inl dart))
        rw [← left.disjointSum_rotation_left right dart]
        exact hrotation _
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inl (left.pairing dart))) ≠
            colour (finSumFinEquiv (Sum.inl dart))
        rw [← left.disjointSum_pairing_left right dart]
        exact hpairing _
    · constructor
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inr (right.rotation dart))) =
            colour (finSumFinEquiv (Sum.inr dart))
        rw [← left.disjointSum_rotation_right right dart]
        exact hrotation _
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inr (right.pairing dart))) ≠
            colour (finSumFinEquiv (Sum.inr dart))
        rw [← left.disjointSum_pairing_right right dart]
        exact hpairing _
  · rintro ⟨⟨hleftRotation, hleftPairing⟩,
      ⟨hrightRotation, hrightPairing⟩⟩
    constructor
    · intro dart
      obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
      cases point with
      | inl old =>
          rw [left.disjointSum_rotation_left right old]
          exact hleftRotation old
      | inr old =>
          rw [left.disjointSum_rotation_right right old]
          exact hrightRotation old
    · intro dart
      obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
      cases point with
      | inl old =>
          rw [left.disjointSum_pairing_left right old]
          exact hleftPairing old
      | inr old =>
          rw [left.disjointSum_pairing_right right old]
          exact hrightPairing old

/-- A first vertex join of two plane maps accepts exactly compatible
pairs of proper colourings, with multiplicity one. -/
theorem properThreeColouring_disjointSum_join_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount)
    (colour : Fin (left.dartCount + right.dartCount) → Fin 3) :
    ProperThreeColouring
        ((left.disjointSum right).joinVertexCorners
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second))) colour ↔
      ProperThreeColouring left
          (disjointSumColourEquiv left right (Fin 3) colour).1 ∧
        ProperThreeColouring right
          (disjointSumColourEquiv left right (Fin 3) colour).2 ∧
        colour (finSumFinEquiv (Sum.inl first)) =
          colour (finSumFinEquiv (Sum.inr second)) := by
  rw [properThreeColouring_joinVertexCorners_iff
    (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inl first))
    (finSumFinEquiv (Sum.inr second))
    (left.disjointSum_not_sameVertex_left_right right
      hleft hright first second) colour,
    properThreeColouring_disjointSum_iff]
  tauto

/-- The same physical join reads the rotation successors of its two
selected corners as its signal values. This is useful when the corner
choice is fixed by an exterior-face route, while the desired relation
is stated at the signal darts. -/
theorem properThreeColouring_disjointSum_join_successor_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount)
    (colour : Fin (left.dartCount + right.dartCount) → Fin 3) :
    ProperThreeColouring
        ((left.disjointSum right).joinVertexCorners
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second))) colour ↔
      let parts := disjointSumColourEquiv left right (Fin 3) colour
      ProperThreeColouring left parts.1 ∧
        ProperThreeColouring right parts.2 ∧
        parts.1 (left.rotation first) =
          parts.2 (right.rotation second) := by
  let parts := disjointSumColourEquiv left right (Fin 3) colour
  have hjoin := properThreeColouring_disjointSum_join_iff
    left right hleft hright first second colour
  change ProperThreeColouring
      ((left.disjointSum right).joinVertexCorners
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inr second))) colour ↔
      ProperThreeColouring left parts.1 ∧
        ProperThreeColouring right parts.2 ∧
        parts.1 first = parts.2 second at hjoin
  rw [hjoin]
  constructor
  · rintro ⟨hl, hr, hselected⟩
    have hfirst := hl.1 first
    have hsecond := hr.1 second
    exact ⟨hl, hr, hfirst.trans (hselected.trans hsecond.symm)⟩
  · rintro ⟨hl, hr, hsignal⟩
    have hfirst := hl.1 first
    have hsecond := hr.1 second
    exact ⟨hl, hr, (hfirst.symm.trans hsignal).trans hsecond⟩

/-- Exact finite-cardinality version of the first attachment law. The
condition on the right is only equality of the two selected colours. -/
theorem card_properThreeColouring_disjointSum_join
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount) :
    Nat.card
        {colour : Fin (left.dartCount + right.dartCount) → Fin 3 //
          ProperThreeColouring
            ((left.disjointSum right).joinVertexCorners
              (finSumFinEquiv (Sum.inl first))
              (finSumFinEquiv (Sum.inr second))) colour} =
      Nat.card
        {pair : (Fin left.dartCount → Fin 3) ×
            (Fin right.dartCount → Fin 3) //
          ProperThreeColouring left pair.1 ∧
            ProperThreeColouring right pair.2 ∧
              pair.1 first = pair.2 second} := by
  classical
  apply Nat.card_congr
  exact Equiv.subtypeEquiv
    (disjointSumColourEquiv left right (Fin 3))
    (fun colour => by
      simpa [disjointSumColourEquiv] using
        (properThreeColouring_disjointSum_join_iff
          left right hleft hright first second colour))

/-- Certified first attachment of a second plane map at a displayed
vertex of the first. -/
def joinDisjointPlanarPottsInput
    (left right : PlanarPottsInput)
    (first : Fin left.val.dartCount)
    (second : Fin right.val.dartCount) :
    PlanarPottsInput :=
  ⟨(left.val.disjointSum right.val).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second)),
    left.val.disjointSum_joinVertexCorners_isPlane right.val
      left.property right.property first second⟩

private theorem indicatorSum_eq_natCard
    {α : Type*} [Fintype α] (predicate : α → Prop)
    [DecidablePred predicate] :
    (∑ point : α, if predicate point then 1 else 0) =
      Nat.card {point : α // predicate point} := by
  letI : Fintype {point : α // predicate point} :=
    Subtype.fintype predicate
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]

/-- The official colouring count after the first plane-map attachment
is the count of compatible old colourings. Each compatible pair has one
extension; the attachment contributes no scalar factor. -/
theorem planarThreeColouringCount_joinDisjoint
    (left right : PlanarPottsInput)
    (first : Fin left.val.dartCount)
    (second : Fin right.val.dartCount) :
    planarThreeColouringCount
        (joinDisjointPlanarPottsInput left right first second) =
      ∑ pair : (Fin left.val.dartCount → Fin 3) ×
          (Fin right.val.dartCount → Fin 3),
        if ProperThreeColouring left.val pair.1 ∧
            ProperThreeColouring right.val pair.2 ∧
              pair.1 first = pair.2 second then 1 else 0 := by
  classical
  unfold planarThreeColouringCount
  simp only [joinDisjointPlanarPottsInput]
  letI : DecidablePred
      (ProperThreeColouring
        ((left.val.disjointSum right.val).joinVertexCorners
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second)))) :=
    Classical.decPred _
  calc
    _ = Nat.card
        {colour : Fin (left.val.dartCount + right.val.dartCount) → Fin 3 //
          ProperThreeColouring
            ((left.val.disjointSum right.val).joinVertexCorners
              (finSumFinEquiv (Sum.inl first))
              (finSumFinEquiv (Sum.inr second))) colour} := by
      convert indicatorSum_eq_natCard
        (ProperThreeColouring
          ((left.val.disjointSum right.val).joinVertexCorners
            (finSumFinEquiv (Sum.inl first))
            (finSumFinEquiv (Sum.inr second)))) using 1
      · apply Finset.sum_congr rfl
        intro colour _
        congr 1
      · rfl
    _ = Nat.card
        {pair : (Fin left.val.dartCount → Fin 3) ×
            (Fin right.val.dartCount → Fin 3) //
          ProperThreeColouring left.val pair.1 ∧
            ProperThreeColouring right.val pair.2 ∧
              pair.1 first = pair.2 second} :=
      card_properThreeColouring_disjointSum_join
        left.val right.val left.property.1 right.property.1
        first second
    _ = _ := (indicatorSum_eq_natCard _).symm

end Undec.Core.Holant.Problem
