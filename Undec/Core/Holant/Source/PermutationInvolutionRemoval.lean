module

public import Undec.Core.Holant.Source.PermutationOrbits

/-!
# Removing one pair from a finite involution

An edge pairing is a fixed-point-free involution.  The Euler induction
unties one selected pair by multiplying with its transposition on the
right.  This file isolates every fact about that operation:

* the selected endpoints become fixed;
* all other values are unchanged;
* the result is still an involution;
* left-multiplying the reduced involution by the same swap restores the
  original involution;
* the support loses exactly the two selected endpoints, so its half-cardinal
  drops by exactly one.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- An involution applied twice returns the original point. -/
theorem involution_apply_apply
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    (point : α) :
    pairing (pairing point) = point := by
  have happly :=
    congrFun
      (congrArg Equiv.toFun hinvolution)
      point
  simpa [Equiv.Perm.mul_apply] using happly

/-- Untie the involution pair containing `point`. -/
def removeInvolutionPair
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (point : α) :
    Equiv.Perm α :=
  pairing * Equiv.swap point (pairing point)

/-- The selected point is fixed after its pair is removed. -/
@[simp]
theorem removeInvolutionPair_apply_selected
    [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    (point : α) :
    removeInvolutionPair pairing point point =
      point := by
  simp [removeInvolutionPair,
    Equiv.Perm.mul_apply,
    involution_apply_apply hinvolution]

/-- The selected point's former partner is also fixed after removal. -/
@[simp]
theorem removeInvolutionPair_apply_partner
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (point : α) :
    removeInvolutionPair pairing point
        (pairing point) =
      pairing point := by
  simp [removeInvolutionPair,
    Equiv.Perm.mul_apply]

/-- Removing one pair leaves the involution unchanged away from its two
endpoints. -/
theorem removeInvolutionPair_apply_other
    [DecidableEq α]
    {pairing : Equiv.Perm α}
    {point other : α}
    (hselected : other ≠ point)
    (hpartner : other ≠ pairing point) :
    removeInvolutionPair pairing point other =
      pairing other := by
  simp [removeInvolutionPair,
    Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne
      hselected hpartner]

/-- Removing a moved pair from an involution leaves an involution. -/
theorem removeInvolutionPair_mul_self
    [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (_hmoved : pairing point ≠ point) :
    removeInvolutionPair pairing point *
        removeInvolutionPair pairing point =
      1 := by
  ext other
  simp only [Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]
  by_cases hselected : other = point
  · subst other
    simp [removeInvolutionPair_apply_selected,
      hinvolution]
  · by_cases hpartner :
      other = pairing point
    · subst other
      simp [removeInvolutionPair_apply_partner]
    · rw [
        removeInvolutionPair_apply_other
          hselected hpartner
      ]
      have hpairingSelected :
          pairing other ≠ point := by
        intro hequal
        have :=
          congrArg pairing hequal
        rw [involution_apply_apply
          hinvolution] at this
        exact hpartner this
      have hpairingPartner :
          pairing other ≠ pairing point := by
        intro hequal
        exact hselected
          (pairing.injective hequal)
      rw [
        removeInvolutionPair_apply_other
          hpairingSelected hpairingPartner,
        involution_apply_apply hinvolution
      ]

/-- For an involution, removing a selected pair can equally be written
with its transposition on the left. -/
theorem removeInvolutionPair_eq_swap_mul
    [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    (point : α) :
    removeInvolutionPair pairing point =
      Equiv.swap point (pairing point) *
        pairing := by
  rw [removeInvolutionPair,
    Equiv.mul_swap_eq_swap_mul,
    involution_apply_apply hinvolution,
    Equiv.swap_comm]

/-- Left-multiplying the reduced involution by the removed pair's swap
restores the original involution. -/
theorem swap_mul_removeInvolutionPair
    [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    (point : α) :
    Equiv.swap point (pairing point) *
        removeInvolutionPair pairing point =
      pairing := by
  rw [removeInvolutionPair_eq_swap_mul
      hinvolution,
    ← mul_assoc,
    Equiv.swap_mul_self,
    one_mul]

/-- The reduced involution's support is exactly the old support with the
selected pair removed. -/
theorem removeInvolutionPair_support
    [Fintype α] [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (hmoved : pairing point ≠ point) :
    (removeInvolutionPair pairing point).support =
      pairing.support \ {point, pairing point} := by
  apply Finset.Subset.antisymm
  · intro other hsupport
    rw [Finset.mem_sdiff]
    constructor
    · rw [Equiv.Perm.mem_support] at hsupport ⊢
      intro hfixed
      apply hsupport
      by_cases hselected : other = point
      · subst other
        exact
          removeInvolutionPair_apply_selected
            hinvolution point
      · by_cases hpartner :
          other = pairing point
        · subst other
          exact
            removeInvolutionPair_apply_partner
              pairing point
        · rw [
            removeInvolutionPair_apply_other
              hselected hpartner,
            hfixed
          ]
    · simp only [Finset.mem_insert,
        Finset.mem_singleton]
      intro hendpoint
      rcases hendpoint with
        rfl | rfl
      · exact
          (Equiv.Perm.mem_support.mp
            hsupport)
          (removeInvolutionPair_apply_selected
            hinvolution _)
      · exact
          (Equiv.Perm.mem_support.mp
            hsupport)
          (removeInvolutionPair_apply_partner
            pairing point)
  · intro other hsupport
    rw [Finset.mem_sdiff,
      Finset.mem_insert,
      Finset.mem_singleton] at hsupport
    obtain ⟨holdSupport, hendpoints⟩ :=
      hsupport
    have hselected : other ≠ point := by
      intro hequal
      exact hendpoints (Or.inl hequal)
    have hpartner :
        other ≠ pairing point := by
      intro hequal
      exact hendpoints (Or.inr hequal)
    rw [Equiv.Perm.mem_support] at holdSupport ⊢
    rw [
      removeInvolutionPair_apply_other
        hselected hpartner
    ]
    exact holdSupport

/-- The old support contains both endpoints of every moved involution
pair. -/
theorem selectedPair_subset_support
    [Fintype α] [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (hmoved : pairing point ≠ point) :
    ({point, pairing point} : Finset α) ⊆
      pairing.support := by
  intro other hother
  simp only [Finset.mem_insert,
    Finset.mem_singleton] at hother
  rcases hother with rfl | rfl
  · exact Equiv.Perm.mem_support.mpr
      hmoved
  · rw [Equiv.Perm.mem_support,
      involution_apply_apply hinvolution]
    exact hmoved.symm

/-- Removing one moved pair decreases support cardinality by exactly two. -/
theorem removeInvolutionPair_support_card_add_two
    [Fintype α] [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (hmoved : pairing point ≠ point) :
    (removeInvolutionPair pairing point).support.card +
        2 =
      pairing.support.card := by
  rw [removeInvolutionPair_support
      hinvolution hmoved,
    Finset.card_sdiff_of_subset
      (selectedPair_subset_support
        hinvolution hmoved),
    Finset.card_pair hmoved.symm]
  have htwo :
      2 ≤ pairing.support.card := by
    rw [← Finset.card_pair hmoved.symm]
    exact Finset.card_le_card
      (selectedPair_subset_support
        hinvolution hmoved)
  omega

/-- Removing one moved involution pair decreases half the support
cardinality by exactly one. -/
theorem removeInvolutionPair_support_half_add_one
    [Fintype α] [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (hmoved : pairing point ≠ point) :
    (removeInvolutionPair pairing point).support.card /
          2 +
        1 =
      pairing.support.card / 2 := by
  have hreducedInvolution :=
    removeInvolutionPair_mul_self
      hinvolution hmoved
  have heven :
      2 ∣
        (removeInvolutionPair
          pairing point).support.card :=
    Equiv.Perm.two_dvd_card_support
      (show
        (removeInvolutionPair pairing point) ^ 2 =
          1 by
        rw [sq]
        exact hreducedInvolution)
  obtain ⟨half, hhalf⟩ := heven
  have hcard :=
    removeInvolutionPair_support_card_add_two
      hinvolution hmoved
  rw [hhalf] at hcard ⊢
  omega

/-- The support cardinality strictly decreases when one moved pair is
removed. -/
theorem removeInvolutionPair_support_card_lt
    [Fintype α] [DecidableEq α]
    {pairing : Equiv.Perm α}
    (hinvolution : pairing * pairing = 1)
    {point : α}
    (hmoved : pairing point ≠ point) :
    (removeInvolutionPair pairing point).support.card <
      pairing.support.card := by
  have hcard :=
    removeInvolutionPair_support_card_add_two
      hinvolution hmoved
  omega

end Undec.Core.Holant.Source.Permutation
