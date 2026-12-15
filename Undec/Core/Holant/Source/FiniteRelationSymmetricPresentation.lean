module

public import Undec.Core.Holant.Source.FiniteRelationBridge

/-! # Generated components under an edge orientation

A finite graph may be presented by a symmetric adjacency relation or
by a choice of one direction for each edge. The generated component
quotient is unchanged; this statement does not assume acyclicity.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FiniteRelation

variable {α : Type*} (R S : α → α → Prop)

theorem eqvGen_iff_of_symmPresentation
    (h : ∀ a b, R a b ↔ S a b ∨ S b a)
    (a b : α) :
    Relation.EqvGen R a b ↔ Relation.EqvGen S a b := by
  constructor
  · intro hpath
    induction hpath with
    | rel x y hxy =>
        rcases (h x y).mp hxy with hforward | hreverse
        · exact Relation.EqvGen.rel _ _ hforward
        · exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ hreverse)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hpath
    exact (Relation.EqvGen.mono
      (fun x y hxy => (h x y).mpr (Or.inl hxy))) a b hpath

noncomputable def closureQuotientEquivOfSymmPresentation
    (h : ∀ a b, R a b ↔ S a b ∨ S b a) :
    ClosureQuotient R ≃ ClosureQuotient S :=
  Quotient.congr (Equiv.refl α)
    (eqvGen_iff_of_symmPresentation R S h)

theorem closureQuotient_card_of_symmPresentation
    (h : ∀ a b, R a b ↔ S a b ∨ S b a) :
    Nat.card (ClosureQuotient R) =
      Nat.card (ClosureQuotient S) :=
  Nat.card_congr (closureQuotientEquivOfSymmPresentation R S h)

end Undec.Core.Holant.Source.FiniteRelation
