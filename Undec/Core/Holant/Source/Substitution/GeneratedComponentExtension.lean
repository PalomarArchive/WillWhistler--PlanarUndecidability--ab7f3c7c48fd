module

public import Undec.Core.Holant.Source.GeneratedComponentTrace
public import Undec.Core.Holant.Source.Substitution.PermutationSplice

/-!
# Reinserted fixed points in a two-permutation component system

Permutation splice proofs compare a smaller survivor carrier with the old
carrier by reinserting the two deleted points as fixed points.  For one
permutation this adds two singleton orbits.  This module proves the joint
two-permutation analogue: fixing both deleted points in both generators
adds exactly two singleton generated components.

The proof exposes an equivalence

```text
components (fixed extension)
  ≃ components (survivor system) ⊕ Bool.
```

The two Boolean values name the reinserted `first` and `second`
components.  The distinctness hypothesis is explicit.

No map, diagram, Euler-characteristic, genus, or planarity theorem is
stated here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*}

/-- Extend both generators from the two-point survivor carrier to the old
carrier, fixing both excluded points. -/
def extendPairFixed [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    PermutationSystem α where
  left :=
    Permutation.extendPairFixed
      first second system.left
  right :=
    Permutation.extendPairFixed
      first second system.right

@[simp]
theorem extendPairFixed_left
    [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    (extendPairFixed first second system).left =
      Permutation.extendPairFixed
        first second system.left :=
  rfl

@[simp]
theorem extendPairFixed_right
    [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    (extendPairFixed first second system).right =
      Permutation.extendPairFixed
        first second system.right :=
  rfl

/-- Classify an old-carrier point as a survivor component, the reinserted
`first` singleton, or the reinserted `second` singleton. -/
def classifyExtendedPoint
    [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    (point : α) :
    system.ComponentQuotient ⊕ Bool :=
  if hfirst : point = first then
    Sum.inr false
  else if hsecond : point = second then
    Sum.inr true
  else
    Sum.inl
      (⟦⟨point, hfirst, hsecond⟩⟧ :
        system.ComponentQuotient)

@[simp]
theorem classifyExtendedPoint_first
    [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    classifyExtendedPoint first second system first =
      Sum.inr false := by
  simp [classifyExtendedPoint]

@[simp]
theorem classifyExtendedPoint_second
    [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    classifyExtendedPoint first second system second =
      Sum.inr true := by
  simp [classifyExtendedPoint, hdistinct.symm]

@[simp]
theorem classifyExtendedPoint_survivor
    [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    (survivor : PairSurvivor first second) :
    classifyExtendedPoint
        first second system survivor.val =
      Sum.inl
        (⟦survivor⟧ :
          system.ComponentQuotient) := by
  simp [classifyExtendedPoint,
    survivor.prop.1, survivor.prop.2]

/-- Inclusion of survivors carries every generated component path to the
fixed extension. -/
theorem connected_extendPairFixed_of_connected
    [Fintype α] [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    {source target : PairSurvivor first second}
    (hconnected :
      system.Connected source target) :
    (extendPairFixed first second system).Connected
      source.val target.val := by
  apply
    Permutation.eqvGen_map_of_rel
      (fun survivor : PairSurvivor first second =>
        survivor.val)
      (sourceRelation := system.Step)
      (targetRelation :=
        (extendPairFixed first second system).Step)
  · intro left right hstep
    rcases hstep with hleft | hright
    · apply Relation.EqvGen.rel _ _
      left
      change
        Permutation.extendPairFixed
            first second system.left left.val =
          right.val
      rw [
        Permutation.extendPairFixed_apply_survivor]
      exact congrArg Subtype.val hleft
    · apply Relation.EqvGen.rel _ _
      right
      change
        Permutation.extendPairFixed
            first second system.right left.val =
          right.val
      rw [
        Permutation.extendPairFixed_apply_survivor]
      exact congrArg Subtype.val hright
  · exact hconnected

/-- One fixed-extension step preserves the displayed survivor-or-singleton
classification. -/
theorem classifyExtendedPoint_step
    [Fintype α] [DecidableEq α]
    (first second : α) (_hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    {source target : α}
    (hstep :
      (extendPairFixed
        first second system).Step source target) :
    classifyExtendedPoint first second system source =
      classifyExtendedPoint
        first second system target := by
  by_cases hsourceFirst : source = first
  · subst source
    have htarget : target = first := by
      rcases hstep with hleft | hright
      · change
          Permutation.extendPairFixed
              first second system.left first =
            target at hleft
        simpa using hleft.symm
      · change
          Permutation.extendPairFixed
              first second system.right first =
            target at hright
        simpa using hright.symm
    subst target
    rfl
  · by_cases hsourceSecond : source = second
    · subst source
      have htarget : target = second := by
        rcases hstep with hleft | hright
        · change
            Permutation.extendPairFixed
                first second system.left second =
              target at hleft
          simpa using hleft.symm
        · change
            Permutation.extendPairFixed
                first second system.right second =
              target at hright
          simpa using hright.symm
      subst target
      rfl
    · let survivor :
          PairSurvivor first second :=
        ⟨source, hsourceFirst, hsourceSecond⟩
      rcases hstep with hleft | hright
      · have htarget :
            target =
              (system.left survivor).val := by
          calc
            target =
                Permutation.extendPairFixed
                  first second system.left source :=
              hleft.symm
            _ = (system.left survivor).val := by
              change
                Permutation.extendPairFixed
                    first second system.left
                    survivor.val =
                  (system.left survivor).val
              rw [
                Permutation.extendPairFixed_apply_survivor]
        rw [htarget]
        change
          classifyExtendedPoint
              first second system survivor.val =
            classifyExtendedPoint
              first second system
                (system.left survivor).val
        rw [classifyExtendedPoint_survivor,
          classifyExtendedPoint_survivor]
        exact congrArg Sum.inl
          (Quotient.sound
            (Relation.EqvGen.rel _ _
              (Or.inl rfl)))
      · have htarget :
            target =
              (system.right survivor).val := by
          calc
            target =
                Permutation.extendPairFixed
                  first second system.right source :=
              hright.symm
            _ = (system.right survivor).val := by
              change
                Permutation.extendPairFixed
                    first second system.right
                    survivor.val =
                  (system.right survivor).val
              rw [
                Permutation.extendPairFixed_apply_survivor]
        rw [htarget]
        change
          classifyExtendedPoint
              first second system survivor.val =
            classifyExtendedPoint
              first second system
                (system.right survivor).val
        rw [classifyExtendedPoint_survivor,
          classifyExtendedPoint_survivor]
        exact congrArg Sum.inl
          (Quotient.sound
            (Relation.EqvGen.rel _ _
              (Or.inr rfl)))

/-- Generated fixed-extension paths preserve classification. -/
theorem classifyExtendedPoint_eq_of_connected
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    {source target : α}
    (hconnected :
      (extendPairFixed first second system).Connected
        source target) :
    classifyExtendedPoint first second system source =
      classifyExtendedPoint
        first second system target := by
  induction hconnected with
  | rel source target hstep =>
      exact classifyExtendedPoint_step
        first second hdistinct system hstep
  | refl point =>
      rfl
  | symm source target _ inductionHypothesis =>
      exact inductionHypothesis.symm
  | trans first middle second _ _
      firstInduction secondInduction =>
      exact firstInduction.trans secondInduction

/-- Map a fixed-extension component to either its survivor component or
one of the two named fixed singletons. -/
noncomputable def extendedComponentToSum
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    (extendPairFixed
        first second system).ComponentQuotient →
      system.ComponentQuotient ⊕ Bool :=
  Quotient.lift
    (classifyExtendedPoint first second system)
    (by
      intro source target hconnected
      exact classifyExtendedPoint_eq_of_connected
        first second hdistinct system hconnected)

/-- Include a survivor component, or select one of the two fixed singleton
components, in the fixed-extension quotient. -/
noncomputable def sumToExtendedComponent
    [Fintype α] [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    system.ComponentQuotient ⊕ Bool →
      (extendPairFixed
        first second system).ComponentQuotient
  | Sum.inl component =>
      Quotient.lift
        (fun survivor =>
          (⟦survivor.val⟧ :
            (extendPairFixed
              first second system).ComponentQuotient))
        (by
          intro source target hconnected
          exact Quotient.sound
            (connected_extendPairFixed_of_connected
              first second system hconnected))
        component
  | Sum.inr false =>
      (⟦first⟧ :
        (extendPairFixed
          first second system).ComponentQuotient)
  | Sum.inr true =>
      (⟦second⟧ :
        (extendPairFixed
          first second system).ComponentQuotient)

@[simp]
theorem extendedComponentToSum_mk
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    (point : α) :
    extendedComponentToSum
        first second hdistinct system
        (⟦point⟧ :
          (extendPairFixed
            first second system).ComponentQuotient) =
      classifyExtendedPoint
        first second system point :=
  rfl

@[simp]
theorem sumToExtendedComponent_inl_mk
    [Fintype α] [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second))
    (survivor : PairSurvivor first second) :
    sumToExtendedComponent first second system
        (Sum.inl
          (⟦survivor⟧ :
            system.ComponentQuotient)) =
      (⟦survivor.val⟧ :
        (extendPairFixed
          first second system).ComponentQuotient) :=
  rfl

@[simp]
theorem sumToExtendedComponent_false
    [Fintype α] [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    sumToExtendedComponent first second system
        (Sum.inr false) =
      (⟦first⟧ :
        (extendPairFixed
          first second system).ComponentQuotient) :=
  rfl

@[simp]
theorem sumToExtendedComponent_true
    [Fintype α] [DecidableEq α]
    (first second : α)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    sumToExtendedComponent first second system
        (Sum.inr true) =
      (⟦second⟧ :
        (extendPairFixed
          first second system).ComponentQuotient) :=
  rfl

/-- Reinserting two distinct fixed points adds exactly two explicitly named
component classes. -/
noncomputable def extendPairFixedComponentQuotientEquiv
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    (extendPairFixed
        first second system).ComponentQuotient ≃
      system.ComponentQuotient ⊕ Bool where
  toFun :=
    extendedComponentToSum
      first second hdistinct system
  invFun :=
    sumToExtendedComponent
      first second system
  left_inv := by
    intro component
    refine Quotient.inductionOn component ?_
    intro point
    by_cases hfirst : point = first
    · subst point
      rw [extendedComponentToSum_mk,
        classifyExtendedPoint_first,
        sumToExtendedComponent_false]
    · by_cases hsecond : point = second
      · subst point
        rw [extendedComponentToSum_mk,
          classifyExtendedPoint_second
            first second hdistinct,
          sumToExtendedComponent_true]
      · let survivor :
            PairSurvivor first second :=
          ⟨point, hfirst, hsecond⟩
        change
          sumToExtendedComponent first second system
              (classifyExtendedPoint
                first second system survivor.val) =
            (⟦survivor.val⟧ :
              (extendPairFixed
                first second system).ComponentQuotient)
        rw [classifyExtendedPoint_survivor,
          sumToExtendedComponent_inl_mk]
  right_inv := by
    intro classified
    cases classified with
    | inl component =>
        refine Quotient.inductionOn component ?_
        intro survivor
        rw [sumToExtendedComponent_inl_mk,
          extendedComponentToSum_mk,
          classifyExtendedPoint_survivor]
    | inr selected =>
        cases selected
        · rw [sumToExtendedComponent_false,
            extendedComponentToSum_mk,
            classifyExtendedPoint_first]
        · rw [sumToExtendedComponent_true,
            extendedComponentToSum_mk,
            classifyExtendedPoint_second
              first second hdistinct]

/-- The fixed extension has the survivor component count plus two. -/
theorem componentCount_extendPairFixed
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (system :
      PermutationSystem
        (PairSurvivor first second)) :
    (extendPairFixed
        first second system).componentCount =
      system.componentCount + 2 := by
  unfold componentCount
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_bool]
  rw [Nat.card_congr
      (extendPairFixedComponentQuotientEquiv
        first second hdistinct system),
    Nat.card_sum,
    hbool]

end Undec.Core.Holant.Source.PermutationSystem
