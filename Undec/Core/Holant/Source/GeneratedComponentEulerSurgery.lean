module

public import Undec.Core.Holant.Source.GeneratedComponentProductOrbit
public import Undec.Core.Holant.Source.GeneratedComponentSum
public import Undec.Core.Holant.Source.GeneratedComponentTrace
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Euler potential under rotation surgery

For a two-permutation system `(rotation, pairing)`, changes to the rotation
leave the edge contribution to a map's component-Euler measure fixed.  The
part which can change is therefore

```text
2 * componentCount
  - orbitCount rotation
  - orbitCount (rotation * pairing).
```

This module names that neutral integer and proves the two safe
left-transposition moves used by orientation-compatible vertex splicing:

* joining rotation cycles from different generated components preserves the
  potential exactly;
* splitting one rotation cycle never increases the potential.

The second statement includes the case where the vertex split disconnects
one generated component.  In that branch the product-orbit/component
correlation forces the face transposition to split as well, so the two new
Euler terms cancel.

There is no map, involution, diagram, boundary, substitution, genus,
planarity, or colouring declaration in this module.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

namespace PermutationSystem

variable {α : Type*}

/-- The rotation-sensitive part of component-Euler measure for a
two-permutation system.  A fixed edge term may be added by a map adapter. -/
noncomputable def eulerPotential
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α) : ℤ :=
  2 * (system.componentCount : ℤ) -
    (orbitCount system.left : ℤ) -
    (orbitCount
      (system.left * system.right) : ℤ)

/-- Euler potential is additive under a literal disjoint sum of
two-permutation systems. -/
theorem eulerPotential_sum
    {β : Type*}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (first : PermutationSystem α)
    (second : PermutationSystem β) :
    (sum first second).eulerPotential =
      first.eulerPotential +
        second.eulerPotential := by
  have hproduct :
      (sum first second).left *
          (sum first second).right =
        Equiv.Perm.sumCongr
          (first.left * first.right)
          (second.left * second.right) := by
    apply Equiv.ext
    intro point
    cases point <;> rfl
  have hleft :
      (sum first second).left =
        Equiv.Perm.sumCongr
          first.left second.left :=
    rfl
  unfold eulerPotential
  rw [componentCount_sum,
    hproduct,
    hleft,
    orbitCount_sumCongr,
    orbitCount_sumCongr]
  push_cast
  ring

/-- Swapping two rotation targets from different generated components
merges one vertex orbit, one face orbit, and one component.  The Euler
potential is therefore unchanged. -/
theorem eulerPotential_swapLeft_eq_of_not_connected
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    {first second : α}
    (hseparate :
      ¬ system.Connected first second) :
    (system.swapLeft first second).eulerPotential =
      system.eulerPotential := by
  have hleftSeparate :
      ¬ system.left.SameCycle first second := by
    intro hsame
    exact hseparate
      (system.connected_of_left_sameCycle hsame)
  have hfaceSeparate :
      ¬ (system.left * system.right).SameCycle
          first second := by
    intro hsame
    exact hseparate
      (system.connected_of_mul_sameCycle hsame)
  have hcomponent :=
    system.componentCount_swapLeft_add_one_of_not_connected
      hseparate
  have hrotation :=
    orbitCount_swap_mul_of_not_sameCycle
      hleftSeparate
  have hface :
      orbitCount
          ((system.swapLeft first second).left *
            (system.swapLeft first second).right) +
          1 =
        orbitCount
          (system.left * system.right) := by
    rw [swapLeft_left, swapLeft_right,
      mul_assoc]
    exact
      orbitCount_swap_mul_of_not_sameCycle
        hfaceSeparate
  have hcomponentInt :
      ((system.swapLeft first second).componentCount : ℤ) +
          1 =
        (system.componentCount : ℤ) := by
    exact_mod_cast hcomponent
  have hrotationInt :
      (orbitCount
          (Equiv.swap first second *
            system.left) : ℤ) +
          1 =
        (orbitCount system.left : ℤ) := by
    exact_mod_cast hrotation
  have hfaceInt :
      (orbitCount
          ((Equiv.swap first second *
              system.left) *
            system.right) : ℤ) +
          1 =
        (orbitCount
          (system.left * system.right) : ℤ) := by
    exact_mod_cast hface
  unfold eulerPotential
  simp only [swapLeft_left, swapLeft_right]
  omega

/-- If a rotation transposition splits one old rotation cycle and its
endpoints remain generated-connected, it cannot increase the Euler
potential. -/
theorem eulerPotential_swapLeft_le_of_left_sameCycle_of_connected
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    {first second : α}
    (hdistinct : first ≠ second)
    (hleftSame :
      system.left.SameCycle first second)
    (hnewConnected :
      (system.swapLeft first second).Connected
        first second) :
    (system.swapLeft first second).eulerPotential ≤
      system.eulerPotential := by
  have holdConnected :
      system.Connected first second :=
    system.connected_of_left_sameCycle hleftSame
  have hcomponent :=
    system.componentCount_swapLeft_eq_of_connected
      holdConnected hnewConnected
  have hrotation :=
    orbitCount_swap_mul_of_sameCycle
      hdistinct hleftSame
  have hfaceProduct :
      (system.swapLeft first second).left *
          (system.swapLeft first second).right =
        Equiv.swap first second *
          (system.left * system.right) := by
    simp only [swapLeft_left, swapLeft_right]
    group
  by_cases hfaceSame :
      (system.left * system.right).SameCycle
        first second
  · have hface :=
      orbitCount_swap_mul_of_sameCycle
        hdistinct hfaceSame
    unfold eulerPotential
    simp only [swapLeft_left, swapLeft_right,
      mul_assoc]
    omega
  · have hface :=
      orbitCount_swap_mul_of_not_sameCycle
        hfaceSame
    unfold eulerPotential
    simp only [swapLeft_left, swapLeft_right,
      mul_assoc]
    omega

/-- If a rotation transposition splits one old rotation cycle and also
splits a generated component, the old face cycle necessarily splits.  The
Euler potential is unchanged. -/
theorem eulerPotential_swapLeft_eq_of_left_sameCycle_of_split
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    {first second : α}
    (hdistinct : first ≠ second)
    (hleftSame :
      system.left.SameCycle first second)
    (hnewSeparate :
      ¬ (system.swapLeft first second).Connected
          first second) :
    (system.swapLeft first second).eulerPotential =
      system.eulerPotential := by
  have holdConnected :
      system.Connected first second :=
    system.connected_of_left_sameCycle hleftSame
  have hcomponent :=
    system.componentCount_swapLeft_eq_add_one_of_split
      holdConnected hnewSeparate
  have hrotation :=
    orbitCount_swap_mul_of_sameCycle
      hdistinct hleftSame
  have hnewFaceSeparate :
      ¬ ((system.swapLeft first second).left *
          (system.swapLeft first second).right).SameCycle
            first second := by
    intro hsame
    exact hnewSeparate
      ((system.swapLeft first second).connected_of_mul_sameCycle
        hsame)
  have hfaceSame :
      (system.left * system.right).SameCycle
        first second := by
    by_contra hfaceSeparate
    apply hnewFaceSeparate
    have hmerged :=
      sameCycle_swap_mul_of_not_sameCycle
        hfaceSeparate
    simpa only [swapLeft_left, swapLeft_right,
      ← mul_assoc] using hmerged
  have hface :=
    orbitCount_swap_mul_of_sameCycle
      hdistinct hfaceSame
  have hfaceProduct :
      (system.swapLeft first second).left *
          (system.swapLeft first second).right =
        Equiv.swap first second *
          (system.left * system.right) := by
    simp only [swapLeft_left, swapLeft_right]
    group
  unfold eulerPotential
  simp only [swapLeft_left, swapLeft_right,
    mul_assoc]
  omega

/-- Splitting an old rotation cycle by one transposition never increases
the Euler potential.  Equal endpoints are handled explicitly as the
identity move. -/
theorem eulerPotential_swapLeft_le_of_left_sameCycle
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    {first second : α}
    (hleftSame :
      system.left.SameCycle first second) :
    (system.swapLeft first second).eulerPotential ≤
      system.eulerPotential := by
  by_cases hdistinct : first = second
  · subst second
    have hidentity :
        system.swapLeft first first =
          system := by
      apply PermutationSystem.ext
      · apply Equiv.ext
        intro point
        simp [swapLeft]
      · rfl
    rw [hidentity]
  · by_cases hnewConnected :
      (system.swapLeft first second).Connected
        first second
    · exact
        system.eulerPotential_swapLeft_le_of_left_sameCycle_of_connected
          hdistinct hleftSame hnewConnected
    · exact
        le_of_eq
          (system.eulerPotential_swapLeft_eq_of_left_sameCycle_of_split
            hdistinct hleftSame hnewConnected)

/-- A proof-carrying certificate that one tagged instruction is a safe
rotation surgery: it either joins different generated components or splits
one old rotation cycle. -/
inductive SafeRotationInstruction
    [Fintype α] [DecidableEq α] :
    SwapInstruction α →
      PermutationSystem α → Prop
  | merge
      (system : PermutationSystem α)
      (first second : α)
      (hseparate :
        ¬ system.Connected first second) :
      SafeRotationInstruction
        { side := .left
          first := first
          second := second }
        system
  | split
      (system : PermutationSystem α)
      (first second : α)
      (hsame :
        system.left.SameCycle first second) :
      SafeRotationInstruction
        { side := .left
          first := first
          second := second }
        system

/-- Every certified safe rotation instruction weakly decreases the Euler
potential. -/
theorem eulerPotential_applySwapInstruction_le_of_safe
    [Fintype α] [DecidableEq α]
    {instruction : SwapInstruction α}
    {system : PermutationSystem α}
    (hsafe :
      SafeRotationInstruction instruction system) :
    (applySwapInstruction
        instruction system).eulerPotential ≤
      system.eulerPotential := by
  cases hsafe with
  | merge system first second hseparate =>
      exact
        le_of_eq
          (system.eulerPotential_swapLeft_eq_of_not_connected
            hseparate)
  | split system first second hsame =>
      exact
        system.eulerPotential_swapLeft_le_of_left_sameCycle
          hsame

/-- A safe trace checks each instruction against the actual system produced
by all preceding instructions. -/
inductive SafeRotationTrace
    [Fintype α] [DecidableEq α] :
    List (SwapInstruction α) →
      PermutationSystem α → Prop
  | nil (system : PermutationSystem α) :
      SafeRotationTrace [] system
  | cons
      (instruction : SwapInstruction α)
      (remaining : List (SwapInstruction α))
      (system : PermutationSystem α)
      (hhead :
        SafeRotationInstruction instruction system)
      (htail :
        SafeRotationTrace remaining
          (applySwapInstruction instruction system)) :
      SafeRotationTrace
        (instruction :: remaining) system

/-- Build a safe trace by checking each displayed instruction against the
system produced by the prefix before it.  This is the audit-facing
eliminator for a concrete finite schedule: a consumer can inspect one local
prefix obligation rather than an inductive proof term. -/
theorem safeRotationTrace_of_prefix
    [Fintype α] [DecidableEq α]
    (instructions :
      List (SwapInstruction α))
    (system : PermutationSystem α)
    (hsafe :
      ∀ prior instruction suffix,
        instructions =
            prior ++ instruction :: suffix →
          SafeRotationInstruction instruction
            (applySwapTrace prior system)) :
    SafeRotationTrace instructions system := by
  induction instructions generalizing system with
  | nil =>
      exact SafeRotationTrace.nil system
  | cons instruction remaining
      inductionHypothesis =>
      apply SafeRotationTrace.cons
      · exact hsafe []
          instruction remaining rfl
      · apply inductionHypothesis
        intro prior current suffix
          hdecomposition
        have hfull :
            instruction :: remaining =
              (instruction :: prior) ++
                current :: suffix := by
          simp only [List.cons_append]
          rw [hdecomposition]
        have hcurrent :=
          hsafe (instruction :: prior)
            current suffix hfull
        simpa only [applySwapTrace] using
          hcurrent

/-- A certified finite safe rotation trace weakly decreases the Euler
potential. -/
theorem eulerPotential_applySwapTrace_le_of_safe
    [Fintype α] [DecidableEq α]
    (instructions : List (SwapInstruction α))
    (system : PermutationSystem α)
    (hsafe :
      SafeRotationTrace instructions system) :
    (applySwapTrace
        instructions system).eulerPotential ≤
      system.eulerPotential := by
  induction hsafe with
  | nil =>
      exact le_rfl
  | cons instruction remaining system
      hhead htail inductionHypothesis =>
      exact
        le_trans inductionHypothesis
          (eulerPotential_applySwapInstruction_le_of_safe
            hhead)

/-- A safe rotation trace changes only the left generator. -/
theorem applySwapTrace_right_eq_of_safe
    [Fintype α] [DecidableEq α]
    (instructions : List (SwapInstruction α))
    (system : PermutationSystem α)
    (hsafe :
      SafeRotationTrace instructions system) :
    (applySwapTrace
      instructions system).right =
        system.right := by
  induction hsafe with
  | nil =>
      rfl
  | cons instruction remaining system
      hhead htail inductionHypothesis =>
      cases hhead with
      | merge system first second hseparate =>
          change
            (applySwapTrace remaining
              (system.swapLeft
                first second)).right =
              system.right
          exact inductionHypothesis
      | split system first second hsame =>
          change
            (applySwapTrace remaining
              (system.swapLeft
                first second)).right =
              system.right
          exact inductionHypothesis

end PermutationSystem

end Undec.Core.Holant.Source
