module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Endpoints of two finite matchings

If one involution is fixed-point-free, the fixed points of another
involution have even cardinality. In particular, a finite component
containing one boundary endpoint must contain a second endpoint.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

theorem twoInvolutions_fixedPoint_not_unique
    {X : Type*} [Fintype X] [DecidableEq X]
    (red blue : Equiv.Perm X)
    (hred : Function.Involutive red)
    (hblue : Function.Involutive blue)
    (hblueFree : ∀ x, blue x ≠ x)
    (first : X) (hfixed : red first = first) :
    ∃ second : X, red second = second ∧ second ≠ first := by
  by_contra hnone
  push Not at hnone
  have hred2 : red ^ 2 = 1 := by
    ext point
    simpa [pow_two, Equiv.Perm.mul_apply] using hred point
  have hblue2 : blue ^ 2 = 1 := by
    ext point
    simpa [pow_two, Equiv.Perm.mul_apply] using hblue point
  have hredSupport : red.supportᶜ = {first} := by
    ext point
    simp only [Finset.mem_compl, Equiv.Perm.mem_support,
      Finset.mem_singleton]
    constructor
    · intro hpoint
      by_contra hne
      exact hne (hnone point (not_ne_iff.mp hpoint))
    · intro hpoint
      subst point
      exact fun hne => hne hfixed
  have hblueSupport : blue.supportᶜ = ∅ := by
    ext point
    simp [hblueFree point]
  have hr := Equiv.Perm.card_compl_support_modEq
    (p := 2) (n := 1) (σ := red) (by simpa using hred2)
  have hb := Equiv.Perm.card_compl_support_modEq
    (p := 2) (n := 1) (σ := blue) (by simpa using hblue2)
  rw [hredSupport] at hr
  rw [hblueSupport] at hb
  simp only [Finset.card_singleton, Finset.card_empty] at hr hb
  change 1 % 2 = Fintype.card X % 2 at hr
  change 0 % 2 = Fintype.card X % 2 at hb
  omega

/-- A connected component under two involutions cannot have exactly
one fixed point of the red involution when blue has no fixed points. -/
theorem twoInvolutions_component_secondFixedPoint
    {X : Type*} [Fintype X] [DecidableEq X]
    (red blue : Equiv.Perm X)
    (hred : Function.Involutive red)
    (hblue : Function.Involutive blue)
    (hblueFree : ∀ x, blue x ≠ x)
    (connected : X → X → Prop)
    (hconnected : Equivalence connected)
    (hredStep : ∀ x, connected x (red x))
    (hblueStep : ∀ x, connected x (blue x))
    (root first : X)
    (hroot : connected root first)
    (hfixed : red first = first) :
    ∃ second : X,
      connected root second ∧ red second = second ∧
      second ≠ first := by
  classical
  let carrier : X → Prop := fun x => connected root x
  have hredCarrier (x : X) : carrier (red x) ↔ carrier x := by
    constructor
    · intro h
      exact hconnected.trans h
        (hconnected.symm (hredStep x))
    · intro h
      exact hconnected.trans h (hredStep x)
  have hblueCarrier (x : X) : carrier (blue x) ↔ carrier x := by
    constructor
    · intro h
      exact hconnected.trans h
        (hconnected.symm (hblueStep x))
    · intro h
      exact hconnected.trans h (hblueStep x)
  let redPart : Equiv.Perm {x // carrier x} :=
    red.subtypePerm hredCarrier
  let bluePart : Equiv.Perm {x // carrier x} :=
    blue.subtypePerm hblueCarrier
  have hredPart : Function.Involutive redPart := by
    intro x
    apply Subtype.ext
    exact hred x.val
  have hbluePart : Function.Involutive bluePart := by
    intro x
    apply Subtype.ext
    exact hblue x.val
  have hbluePartFree (x : {x // carrier x}) : bluePart x ≠ x := by
    intro heq
    apply hblueFree x.val
    exact congrArg Subtype.val heq
  let firstPart : {x // carrier x} := ⟨first, hroot⟩
  have hfixedPart : redPart firstPart = firstPart := by
    apply Subtype.ext
    exact hfixed
  obtain ⟨second, hsecondFixed, hsecondNe⟩ :=
    twoInvolutions_fixedPoint_not_unique
      redPart bluePart hredPart hbluePart hbluePartFree
      firstPart hfixedPart
  refine ⟨second.val, second.property, ?_, ?_⟩
  · exact congrArg Subtype.val hsecondFixed
  · intro heq
    apply hsecondNe
    exact Subtype.ext heq

end Undec.Core.Holant.Source
