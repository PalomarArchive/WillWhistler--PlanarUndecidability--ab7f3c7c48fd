module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionStep

/-!
# A third vertex stays distinct after one non-loop contraction

Joining the first two vertex cycles cannot absorb a third cycle. This
is the invariant needed to contract the next edge of a literal train:
the seam end of that edge lies on the joined vertex, while its factor
end lies in a distinct original vertex cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- Removing a displayed two-cycle from an involution leaves an
involution on the survivors. This keeps the edge-pairing law available
at every subsequent contraction step. -/
theorem erasePair_involutive_of_pair
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : permutation first = second)
    (hinvolutive : Function.Involutive permutation) :
    Function.Involutive (erasePair permutation first second hdistinct) := by
  have hback : permutation second = first := by
    rw [← hpair]
    exact hinvolutive first
  intro point
  have hneFirst : permutation point.val ≠ first := by
    intro h
    have h' := congrArg permutation h
    rw [hinvolutive point.val, hpair] at h'
    exact point.prop.2 h'
  have hneSecond : permutation point.val ≠ second := by
    intro h
    have h' := congrArg permutation h
    rw [hinvolutive point.val, hback] at h'
    exact point.prop.1 h'
  rw [erasePair_apply_of_image_ne permutation first second hdistinct
    point hneFirst hneSecond]
  have hneFirst' : permutation (permutation point.val) ≠ first := by
    rw [hinvolutive point.val]
    exact point.prop.1
  have hneSecond' : permutation (permutation point.val) ≠ second := by
    rw [hinvolutive point.val]
    exact point.prop.2
  rw [erasePair_apply_of_image_ne permutation first second hdistinct
    ⟨permutation point.val, hneFirst, hneSecond⟩
    hneFirst' hneSecond']
  apply Subtype.ext
  exact hinvolutive point.val

/-- A different displayed pairing is unchanged by deleting two
other darts. -/
theorem erasePair_preserves_surviving_pair
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (source target : PairSurvivor first second)
    (hpair : permutation source.val = target.val) :
    erasePair permutation first second hdistinct source = target := by
  rw [erasePair_apply_of_image_ne permutation first second hdistinct
    source (hpair ▸ target.prop.1) (hpair ▸ target.prop.2)]
  apply Subtype.ext
  exact hpair

variable [Fintype α]

/-- A surviving dart in the second selected vertex cycle and one in
a third vertex cycle remain in different cycles after contraction. -/
theorem contractNonloopEdge_not_sameCycle_of_thirdCycle
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ system.left.SameCycle first second)
    (middle far : PairSurvivor first second)
    (hmiddle : system.left.SameCycle middle.val second)
    (hfarFirst : ¬ system.left.SameCycle far.val first)
    (hfarSecond : ¬ system.left.SameCycle far.val second) :
    ¬ (system.contractNonloopEdge first second hdistinct).left.SameCycle
        middle far := by
  intro hsame
  have hjoined :
      (Equiv.swap (system.left first) (system.left second) *
        system.left).SameCycle middle.val far.val :=
    ((sameCycle_erasePair_iff
      (Equiv.swap (system.left first) (system.left second) *
        system.left) first second hdistinct middle far).mp hsame)
  have hfirstNext :
      ¬ system.left.SameCycle (system.left first) (system.left second) := by
    intro h
    apply hseparate
    exact ((Equiv.Perm.sameCycle_apply_left).mp h).trans
      ((Equiv.Perm.sameCycle_apply_left).mpr
        (Equiv.Perm.SameCycle.refl system.left second))
  have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
    (permutation := system.left)
    (first := system.left first)
    (second := system.left second)
    hfirstNext hjoined
  have hmiddleClass :
      (⟦middle.val⟧ : OrbitQuotient system.left) =
        (⟦system.left second⟧ : OrbitQuotient system.left) := by
    apply Quotient.sound
    exact hmiddle.trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left second))
  have hfarNotSecond :
      (⟦far.val⟧ : OrbitQuotient system.left) ≠
        (⟦system.left second⟧ : OrbitQuotient system.left) := by
    intro h
    exact hfarSecond ((Quotient.exact h).trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left second)).symm)
  rw [hmiddleClass, normaliseMergedOrbit_second] at hnormal
  simp only [normaliseMergedOrbit, ite_eq_right hfarNotSecond] at hnormal
  exact hfarFirst ((Quotient.exact hnormal).symm.trans
    ((Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)).symm)

/-- The same third-cycle invariant when the surviving dart belongs
to the first selected endpoint's old vertex cycle. -/
theorem contractNonloopEdge_not_sameCycle_of_firstThirdCycle
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ system.left.SameCycle first second)
    (middle far : PairSurvivor first second)
    (hmiddle : system.left.SameCycle middle.val first)
    (hfarFirst : ¬ system.left.SameCycle far.val first)
    (hfarSecond : ¬ system.left.SameCycle far.val second) :
    ¬ (system.contractNonloopEdge first second hdistinct).left.SameCycle
        middle far := by
  intro hsame
  have hjoined :
      (Equiv.swap (system.left first) (system.left second) *
        system.left).SameCycle middle.val far.val :=
    ((sameCycle_erasePair_iff
      (Equiv.swap (system.left first) (system.left second) *
        system.left) first second hdistinct middle far).mp hsame)
  have hfirstNext :
      ¬ system.left.SameCycle (system.left first) (system.left second) := by
    intro h
    apply hseparate
    exact ((Equiv.Perm.sameCycle_apply_left).mp h).trans
      ((Equiv.Perm.sameCycle_apply_left).mpr
        (Equiv.Perm.SameCycle.refl system.left second))
  have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
    (permutation := system.left)
    (first := system.left first)
    (second := system.left second)
    hfirstNext hjoined
  have hmiddleClass :
      (⟦middle.val⟧ : OrbitQuotient system.left) =
        (⟦system.left first⟧ : OrbitQuotient system.left) := by
    apply Quotient.sound
    exact hmiddle.trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left first))
  have hfarNotSecond :
      (⟦far.val⟧ : OrbitQuotient system.left) ≠
        (⟦system.left second⟧ : OrbitQuotient system.left) := by
    intro h
    exact hfarSecond ((Quotient.exact h).trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left second)).symm)
  rw [hmiddleClass, normaliseMergedOrbit_first
    system.left (system.left first) (system.left second) hfirstNext] at hnormal
  simp only [normaliseMergedOrbit, ite_eq_right hfarNotSecond] at hnormal
  exact hfarFirst ((Quotient.exact hnormal).symm.trans
    ((Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)).symm)

/-- The next edge out of either endpoint of a freshly contracted
non-loop edge remains non-loop when its other endpoint is a third
original vertex cycle. -/
theorem contractNonloopEdge_not_sameCycle_of_selectedThirdCycle
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ system.left.SameCycle first second)
    (middle far : PairSurvivor first second)
    (hmiddle : system.left.SameCycle middle.val first ∨
      system.left.SameCycle middle.val second)
    (hfarFirst : ¬ system.left.SameCycle far.val first)
    (hfarSecond : ¬ system.left.SameCycle far.val second) :
    ¬ (system.contractNonloopEdge first second hdistinct).left.SameCycle
        middle far := by
  rcases hmiddle with hfirst | hsecond
  · exact system.contractNonloopEdge_not_sameCycle_of_firstThirdCycle
      first second hdistinct hseparate middle far hfirst
      hfarFirst hfarSecond
  · exact system.contractNonloopEdge_not_sameCycle_of_thirdCycle
      first second hdistinct hseparate middle far hsecond
      hfarFirst hfarSecond

/-- Outside the old second endpoint's vertex cycle, contraction
preserves the old cycle relation exactly. The first endpoint's cycle
is retained as the name of the merged cycle. -/
theorem contractNonloopEdge_sameCycle_iff_of_not_secondCycle
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ system.left.SameCycle first second)
    (left right : PairSurvivor first second)
    (hleft : ¬ system.left.SameCycle left.val second)
    (hright : ¬ system.left.SameCycle right.val second) :
    (system.contractNonloopEdge first second hdistinct).left.SameCycle
        left right ↔ system.left.SameCycle left.val right.val := by
  have hfirstNext :
      ¬ system.left.SameCycle (system.left first) (system.left second) := by
    intro h
    apply hseparate
    exact ((Equiv.Perm.sameCycle_apply_left).mp h).trans
      ((Equiv.Perm.sameCycle_apply_left).mpr
        (Equiv.Perm.SameCycle.refl system.left second))
  have hleftNotSecond :
      (⟦left.val⟧ : OrbitQuotient system.left) ≠
        (⟦system.left second⟧ : OrbitQuotient system.left) := by
    intro h
    exact hleft ((Quotient.exact h).trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left second)).symm)
  have hrightNotSecond :
      (⟦right.val⟧ : OrbitQuotient system.left) ≠
        (⟦system.left second⟧ : OrbitQuotient system.left) := by
    intro h
    exact hright ((Quotient.exact h).trans
      ((Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl system.left second)).symm)
  constructor
  · intro hsame
    have hjoined :
        (Equiv.swap (system.left first) (system.left second) *
          system.left).SameCycle left.val right.val :=
      ((sameCycle_erasePair_iff
        (Equiv.swap (system.left first) (system.left second) *
          system.left) first second hdistinct left right).mp hsame)
    have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
      (permutation := system.left)
      (first := system.left first)
      (second := system.left second)
      hfirstNext hjoined
    simp only [normaliseMergedOrbit, ite_eq_right hleftNotSecond,
      ite_eq_right hrightNotSecond] at hnormal
    exact Quotient.exact hnormal
  · intro hsame
    apply (sameCycle_erasePair_iff
      (Equiv.swap (system.left first) (system.left second) *
        system.left) first second hdistinct left right).mpr
    exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hfirstNext hsame

/-- Exact cycle quotient after contraction: the old second endpoint
class is renamed to the old first endpoint class, and every other
old class keeps its name. This is the finite-state invariant for
iterating contractions along a path. -/
theorem contractNonloopEdge_sameCycle_iff_normalisedOldOrbit
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ system.left.SameCycle first second)
    (left right : PairSurvivor first second) :
    (system.contractNonloopEdge first second hdistinct).left.SameCycle
        left right ↔
      normaliseMergedOrbit system.left
        (system.left first) (system.left second)
        (⟦left.val⟧ : OrbitQuotient system.left) =
      normaliseMergedOrbit system.left
        (system.left first) (system.left second)
        (⟦right.val⟧ : OrbitQuotient system.left) := by
  have hfirstNext :
      ¬ system.left.SameCycle (system.left first) (system.left second) := by
    intro h
    apply hseparate
    exact ((Equiv.Perm.sameCycle_apply_left).mp h).trans
      ((Equiv.Perm.sameCycle_apply_left).mpr
        (Equiv.Perm.SameCycle.refl system.left second))
  let joined := Equiv.swap (system.left first) (system.left second) *
    system.left
  let orbitEquiv := mergeOrbitQuotientEquiv system.left
    (system.left first) (system.left second) hfirstNext
  have hleftValue :
      (orbitEquiv (⟦left.val⟧ : OrbitQuotient joined)).val =
        normaliseMergedOrbit system.left
          (system.left first) (system.left second)
          (⟦left.val⟧ : OrbitQuotient system.left) := rfl
  have hrightValue :
      (orbitEquiv (⟦right.val⟧ : OrbitQuotient joined)).val =
        normaliseMergedOrbit system.left
          (system.left first) (system.left second)
          (⟦right.val⟧ : OrbitQuotient system.left) := rfl
  constructor
  · intro hsame
    have hjoined : joined.SameCycle left.val right.val :=
      (sameCycle_erasePair_iff joined first second hdistinct
        left right).mp hsame
    have heq :
        (⟦left.val⟧ : OrbitQuotient joined) = ⟦right.val⟧ :=
      Quotient.sound hjoined
    have himage := congrArg orbitEquiv heq
    exact hleftValue.symm.trans
      ((congrArg Subtype.val himage).trans hrightValue)
  · intro hnormal
    have himage :
        orbitEquiv (⟦left.val⟧ : OrbitQuotient joined) =
          orbitEquiv (⟦right.val⟧ : OrbitQuotient joined) := by
      apply Subtype.ext
      exact hleftValue.trans (hnormal.trans hrightValue.symm)
    have heq := orbitEquiv.injective himage
    exact (sameCycle_erasePair_iff joined first second hdistinct
      left right).mpr (Quotient.exact heq)

end Undec.Core.Holant.Source.PermutationSystem
