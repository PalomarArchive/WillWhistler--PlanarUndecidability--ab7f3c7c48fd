module

public import Undec.Core.Holant.Source.PermutationInvolutionRemoval
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Parity of the finite-permutation Euler expression

For a finite permutation `rotation` and an involution `pairing`, the integer

`orbitCount rotation + orbitCount (rotation * pairing)
  - pairing.support.card / 2`

is even.  This is the parity half complementing the separately audited
Euler inequality.

The proof removes one involution pair.  Its face transposition either
changes the orbit count in the same direction as the edge count, leaving
the expression fixed, or changes it in the opposite direction, changing
the expression by two.

This module imports no map, component, genus, planarity, substitution, or
colouring theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- The permutation-orbit Euler expression of a rotation and an
involutive pairing. -/
def eulerOrbitExpression
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α) : ℤ :=
  (orbitCount rotation : ℤ) +
    (orbitCount (rotation * pairing) : ℤ) -
    (pairing.support.card / 2 : ℕ)

/-- **Euler parity.**  The orbit Euler expression of every finite
permutation and involution is even. -/
theorem eulerOrbitExpression_even
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolution : pairing * pairing = 1) :
    Even (eulerOrbitExpression
      rotation pairing) := by
  suffices hinduction :
      ∀ supportCard
        (rotation pairing : Equiv.Perm α),
        pairing * pairing = 1 →
        pairing.support.card = supportCard →
        Even (eulerOrbitExpression
          rotation pairing)
    from
      hinduction pairing.support.card
        rotation pairing hinvolution rfl
  intro supportCard
  induction supportCard using Nat.strongRecOn with
  | ind supportCard inductionHypothesis =>
      intro rotation pairing hinvolution
        hsupportCard
      by_cases hempty :
          pairing.support = ∅
      · have hpairingOne :
            pairing = 1 := by
          ext point
          have hnotSupport :
              point ∉ pairing.support := by
            rw [hempty]
            exact Finset.notMem_empty point
          rwa [Equiv.Perm.notMem_support] at hnotSupport
        subst pairing
        refine
          ⟨(orbitCount rotation : ℤ), ?_⟩
        simp [eulerOrbitExpression]
      · obtain ⟨selected, hselectedSupport⟩ :=
          Finset.nonempty_of_ne_empty hempty
        have hmoved :
            pairing selected ≠ selected :=
          Equiv.Perm.mem_support.mp
            hselectedSupport
        let partner := pairing selected
        let reduced :=
          removeInvolutionPair pairing selected
        have hdistinct :
            selected ≠ partner :=
          hmoved.symm
        have hreducedInvolution :
            reduced * reduced = 1 :=
          removeInvolutionPair_mul_self
            hinvolution hmoved
        have hreducedSupportLt :
            reduced.support.card <
              supportCard := by
          rw [← hsupportCard]
          exact
            removeInvolutionPair_support_card_lt
              hinvolution hmoved
        have hreducedEven :=
          inductionHypothesis
            reduced.support.card
            hreducedSupportLt
            rotation reduced
            hreducedInvolution rfl
        obtain ⟨half, hhalf⟩ :=
          hreducedEven
        have hfacePermutation :
            rotation * pairing =
              (rotation * reduced) *
                Equiv.swap selected partner := by
          simp only [reduced, partner,
            removeInvolutionPair]
          rw [mul_assoc, mul_assoc,
            Equiv.swap_mul_self, mul_one]
        have hsupportHalf :=
          removeInvolutionPair_support_half_add_one
            hinvolution hmoved
        have hsupportHalfInt :
            ((reduced.support.card / 2 : ℕ) : ℤ) +
                1 =
              (pairing.support.card / 2 : ℕ) := by
          exact_mod_cast hsupportHalf
        by_cases hsameFace :
            (rotation * reduced).SameCycle
              selected partner
        · have hfaceCount :
              orbitCount (rotation * pairing) =
                orbitCount (rotation * reduced) +
                  1 := by
            rw [hfacePermutation]
            exact
              orbitCount_mul_swap_of_sameCycle
                hdistinct hsameFace
          have hfaceCountInt :
              (orbitCount
                  (rotation * pairing) : ℤ) =
                (orbitCount
                    (rotation * reduced) : ℤ) +
                  1 := by
            exact_mod_cast hfaceCount
          refine ⟨half, ?_⟩
          unfold eulerOrbitExpression at hhalf ⊢
          omega
        · have hfaceCount :
              orbitCount (rotation * pairing) +
                  1 =
                orbitCount
                  (rotation * reduced) := by
            rw [hfacePermutation]
            exact
              orbitCount_mul_swap_of_not_sameCycle
                hsameFace
          have hfaceCountInt :
              (orbitCount
                  (rotation * pairing) : ℤ) +
                  1 =
                (orbitCount
                    (rotation * reduced) : ℤ) := by
            exact_mod_cast hfaceCount
          refine ⟨half - 1, ?_⟩
          unfold eulerOrbitExpression at hhalf ⊢
          omega

end Undec.Core.Holant.Source.Permutation
