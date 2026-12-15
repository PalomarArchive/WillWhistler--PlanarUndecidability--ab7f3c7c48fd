module

public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Separation of unselected orbits after a merge swap

When two distinct permutation cycles are merged by a target swap, two
old points outside the removed second cycle remain in different new
cycles if their old cycles were different.  This follows directly from
the existing normalised-orbit quotient, and is needed to certify that
later gadget ports remain distinct after an initial attachment.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The first merge cannot join two other old cycles. Both displayed
points avoid the old cycle of `secondTarget`. -/
theorem not_sameCycle_swap_mul_of_avoids_second
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget left right : α)
    (hselectedSeparate :
      ¬permutation.SameCycle firstTarget secondTarget)
    (hleftAvoids : ¬permutation.SameCycle left secondTarget)
    (hrightAvoids : ¬permutation.SameCycle right secondTarget)
    (hseparate : ¬permutation.SameCycle left right) :
    ¬(Equiv.swap firstTarget secondTarget * permutation).SameCycle
      left right := by
  intro hjoined
  have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
    hselectedSeparate hjoined
  have hleftClass :
      (⟦left⟧ : OrbitQuotient permutation) ≠
        (⟦secondTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hleftAvoids
  have hrightClass :
      (⟦right⟧ : OrbitQuotient permutation) ≠
        (⟦secondTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hrightAvoids
  simp only [normaliseMergedOrbit,
    ite_eq_right hleftClass, ite_eq_right hrightClass] at hnormal
  exact hseparate (Quotient.exact hnormal)

/-- Symmetric form of the merge-separation law: the two old points
avoid the first selected cycle.  The swap of the two targets is the
same physical vertex join. -/
theorem not_sameCycle_swap_mul_of_avoids_first
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget left right : α)
    (hselectedSeparate :
      ¬permutation.SameCycle firstTarget secondTarget)
    (hleftAvoids : ¬permutation.SameCycle left firstTarget)
    (hrightAvoids : ¬permutation.SameCycle right firstTarget)
    (hseparate : ¬permutation.SameCycle left right) :
    ¬(Equiv.swap firstTarget secondTarget * permutation).SameCycle
      left right := by
  have hselectedReverse :
      ¬permutation.SameCycle secondTarget firstTarget := by
    intro hsame
    exact hselectedSeparate hsame.symm
  simpa only [Equiv.swap_comm firstTarget secondTarget] using
    not_sameCycle_swap_mul_of_avoids_second permutation
      secondTarget firstTarget left right
      hselectedReverse hleftAvoids hrightAvoids hseparate

/-- A vertex cycle untouched by either selected cycle remains
separate from every old cycle that was separate from it, even if
that other cycle is one of the two being merged. -/
theorem not_sameCycle_swap_mul_of_left_avoids_both
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget left right : α)
    (hselectedSeparate :
      ¬permutation.SameCycle firstTarget secondTarget)
    (hleftAvoidsFirst :
      ¬permutation.SameCycle left firstTarget)
    (hleftAvoidsSecond :
      ¬permutation.SameCycle left secondTarget)
    (hseparate : ¬permutation.SameCycle left right) :
    ¬(Equiv.swap firstTarget secondTarget * permutation).SameCycle
      left right := by
  intro hjoined
  have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
    hselectedSeparate hjoined
  have hleftClassFirst :
      (⟦left⟧ : OrbitQuotient permutation) ≠
        (⟦firstTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hleftAvoidsFirst
  have hleftClassSecond :
      (⟦left⟧ : OrbitQuotient permutation) ≠
        (⟦secondTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hleftAvoidsSecond
  have hleftRight :
      (⟦left⟧ : OrbitQuotient permutation) ≠
        (⟦right⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hseparate
  by_cases hrightSecond :
      (⟦right⟧ : OrbitQuotient permutation) =
        (⟦secondTarget⟧ : OrbitQuotient permutation)
  · simp only [normaliseMergedOrbit,
      ite_eq_right hleftClassSecond, ite_eq_left hrightSecond] at hnormal
    exact hleftClassFirst hnormal
  · simp only [normaliseMergedOrbit,
      ite_eq_right hleftClassSecond, ite_eq_right hrightSecond] at hnormal
    exact hleftRight hnormal

end Undec.Core.Holant.Source.Permutation
