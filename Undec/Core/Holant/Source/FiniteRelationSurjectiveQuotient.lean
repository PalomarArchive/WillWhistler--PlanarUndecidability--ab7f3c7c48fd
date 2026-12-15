module

public import Undec.Core.Holant.Source.FiniteRelationClosureEquiv
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Component quotients under a surjective vertex classifier

A public map presents graph vertices as rotation orbits of darts. The
dart-to-orbit classifier is surjective, but not generally injective.
These lemmas identify generated component relations and their quotients
when every classifier fibre is already connected by the source relation
and each target generator lifts to a source path.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FiniteRelation

variable {α β : Type*}

theorem eqvGen_iff_of_surjective
    (R : α → α → Prop) (S : β → β → Prop)
    (f : α → β) (hsurj : Function.Surjective f)
    (hforward : ∀ a b, R a b →
      Relation.EqvGen S (f a) (f b))
    (hbackward : ∀ x y, S x y →
      ∃ a b, f a = x ∧ f b = y ∧ Relation.EqvGen R a b)
    (hfibre : ∀ a b, f a = f b → Relation.EqvGen R a b)
    (a b : α) :
    Relation.EqvGen R a b ↔ Relation.EqvGen S (f a) (f b) := by
  classical
  let liftRep : β → α := fun x => Classical.choose (hsurj x)
  have hliftRep (x : β) : f (liftRep x) = x :=
    Classical.choose_spec (hsurj x)
  have hstep : ∀ x y, S x y →
      Relation.EqvGen R (liftRep x) (liftRep y) := by
    intro x y hxy
    obtain ⟨left, right, hleft, hright, hpath⟩ :=
      hbackward x y hxy
    exact Relation.EqvGen.trans _ _ _
      (hfibre (liftRep x) left
        ((hliftRep x).trans hleft.symm))
      (Relation.EqvGen.trans _ _ _ hpath
        (hfibre right (liftRep y)
          (hright.trans (hliftRep y).symm)))
  constructor
  · exact Undec.Core.Holant.Source.Permutation.eqvGen_map_of_rel
      f hforward
  · intro hpath
    have hliftRepPath :=
      Undec.Core.Holant.Source.Permutation.eqvGen_map_of_rel
        liftRep hstep hpath
    exact Relation.EqvGen.trans _ _ _
      (hfibre a (liftRep (f a))
        (hliftRep (f a)).symm)
      (Relation.EqvGen.trans _ _ _ hliftRepPath
        (hfibre (liftRep (f b)) b
          (hliftRep (f b))))

/-- The component quotient of a presented graph is invariant under a
surjective vertex classifier with connected fibres and liftable edges. -/
noncomputable def closureQuotientEquivOfSurjective
    (R : α → α → Prop) (S : β → β → Prop)
    (f : α → β) (hsurj : Function.Surjective f)
    (hforward : ∀ a b, R a b →
      Relation.EqvGen S (f a) (f b))
    (hbackward : ∀ x y, S x y →
      ∃ a b, f a = x ∧ f b = y ∧ Relation.EqvGen R a b)
    (hfibre : ∀ a b, f a = f b → Relation.EqvGen R a b) :
    ClosureQuotient R ≃ ClosureQuotient S := by
  let map : ClosureQuotient R → ClosureQuotient S :=
    Quotient.lift (fun a => (⟦f a⟧ : ClosureQuotient S))
      (by
        intro a b hab
        exact Quotient.sound
          ((eqvGen_iff_of_surjective R S f hsurj hforward
            hbackward hfibre a b).mp hab))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro first second heq
    induction first using Quotient.inductionOn with
    | _ a =>
      induction second using Quotient.inductionOn with
      | _ b =>
        apply Quotient.sound
        exact (eqvGen_iff_of_surjective R S f hsurj hforward
          hbackward hfibre a b).mpr (Quotient.exact heq)
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      obtain ⟨point, rfl⟩ := hsurj vertex
      exact ⟨⟦point⟧, rfl⟩

end Undec.Core.Holant.Source.FiniteRelation
