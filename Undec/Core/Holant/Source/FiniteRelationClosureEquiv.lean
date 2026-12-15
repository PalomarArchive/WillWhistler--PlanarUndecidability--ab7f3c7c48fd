module

public import Undec.Core.Holant.Source.FiniteRelationSymmetricPresentation

/-!
# Component quotients under an exact graph relabelling

A bijection of vertices that preserves the generating edge relation
in both directions also identifies the generated connectivity
quotients. This is independent of graph orientation or acyclicity.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FiniteRelation

variable {α β : Type*}

theorem eqvGen_iff_of_equiv
    (R : α → α → Prop) (S : β → β → Prop)
    (e : α ≃ β)
    (h : ∀ a b, R a b ↔ S (e a) (e b))
    (a b : α) :
    Relation.EqvGen R a b ↔
      Relation.EqvGen S (e a) (e b) := by
  have hback : ∀ x y : β,
      S x y ↔ R (e.symm x) (e.symm y) := by
    intro x y
    simpa only [e.apply_symm_apply] using
      (h (e.symm x) (e.symm y)).symm
  constructor
  · intro hpath
    induction hpath with
    | rel x y hxy =>
        exact Relation.EqvGen.rel _ _ ((h x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hpath
    have htransport : ∀ x y : β,
        Relation.EqvGen S x y →
          Relation.EqvGen R (e.symm x) (e.symm y) := by
      intro x y hpath
      induction hpath with
      | rel x y hxy =>
          exact Relation.EqvGen.rel _ _ ((hback x y).mp hxy)
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [e.symm_apply_apply] using
      htransport (e a) (e b) hpath

noncomputable def closureQuotientEquivOfEquiv
    (R : α → α → Prop) (S : β → β → Prop)
    (e : α ≃ β)
    (h : ∀ a b, R a b ↔ S (e a) (e b)) :
    ClosureQuotient R ≃ ClosureQuotient S :=
  Quotient.congr e (eqvGen_iff_of_equiv R S e h)

theorem closureQuotient_card_of_equiv
    (R : α → α → Prop) (S : β → β → Prop)
    (e : α ≃ β)
    (h : ∀ a b, R a b ↔ S (e a) (e b)) :
    Nat.card (ClosureQuotient R) =
      Nat.card (ClosureQuotient S) :=
  Nat.card_congr (closureQuotientEquivOfEquiv R S e h)

end Undec.Core.Holant.Source.FiniteRelation
