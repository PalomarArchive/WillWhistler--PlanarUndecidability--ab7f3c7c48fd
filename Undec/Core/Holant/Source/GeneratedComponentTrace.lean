module

public import Undec.Core.Holant.Source.GeneratedComponents

/-!
# Sequential swap traces for two-permutation components

This module packages the one-swap component theorem into a sequential
trace.  Each instruction names:

* which of the two generators is changed; and
* the two endpoints of the left-multiplying transposition.

The effect of an instruction is classified against both the current system
and the resulting system.  It is `merge`, `unchanged`, or `split`, with
signed contribution `-1`, `0`, or `1`.  Equal endpoints fall into the
`unchanged` branch automatically.

The definitions are proof-side and currently use classical decisions for
generated connectivity.  A later effectivity layer may replace those
decisions by bounded finite reachability without changing any theorem in
this file.

There is no map, diagram, Euler-characteristic, genus, or planarity
dependency here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

variable {α : Type*}

/-- Which generator receives one left-multiplying transposition. -/
inductive GeneratorSide where
  | left
  | right
  deriving DecidableEq, Repr

/-- One tagged transposition in a two-permutation component trace. -/
structure SwapInstruction (α : Type*) where
  side : GeneratorSide
  first : α
  second : α

/-- Apply one tagged transposition. -/
def applySwapInstruction [DecidableEq α]
    (instruction : SwapInstruction α)
    (system : PermutationSystem α) :
    PermutationSystem α :=
  match instruction.side with
  | .left =>
      system.swapLeft
        instruction.first instruction.second
  | .right =>
      system.swapRight
        instruction.first instruction.second

/-- The three possible changes in generated component count. -/
inductive SwapEffect where
  | merge
  | unchanged
  | split
  deriving DecidableEq, Repr

/-- Signed change in component count represented by one effect. -/
def SwapEffect.delta : SwapEffect → ℤ
  | .merge => -1
  | .unchanged => 0
  | .split => 1

/-- Classify one instruction at the system on which it actually acts.

If its endpoints were in different old components, it is a merge.  If they
were connected before but disconnected afterwards, it is a split.
Otherwise it is unchanged. -/
noncomputable def swapEffect
    [Fintype α] [DecidableEq α]
    (instruction : SwapInstruction α)
    (system : PermutationSystem α) :
    SwapEffect := by
  classical
  exact
    if
        ¬ system.Connected
          instruction.first instruction.second
    then
      .merge
    else if
        ¬ (applySwapInstruction instruction system).Connected
          instruction.first instruction.second
    then
      .split
    else
      .unchanged

/-- Exact signed component-count equation for one tagged swap. -/
theorem componentCount_applySwapInstruction
    [Fintype α] [DecidableEq α]
    (instruction : SwapInstruction α)
    (system : PermutationSystem α) :
    ((applySwapInstruction
        instruction system).componentCount : ℤ) =
      (system.componentCount : ℤ) +
        (swapEffect instruction system).delta := by
  classical
  cases instruction with
  | mk side first second =>
      cases side with
      | left =>
          by_cases hold :
              ¬ system.Connected first second
          · have hcount :=
              system.componentCount_swapLeft_add_one_of_not_connected
                hold
            have hcountInt :
                ((system.swapLeft
                    first second).componentCount : ℤ) + 1 =
                  (system.componentCount : ℤ) := by
              exact_mod_cast hcount
            simp [applySwapInstruction, swapEffect,
              hold, SwapEffect.delta]
            omega
          · have holdConnected :
                system.Connected first second :=
              Classical.byContradiction
                (fun h => hold h)
            by_cases hnew :
                ¬ (system.swapLeft
                    first second).Connected
                      first second
            · have hcount :=
                system.componentCount_swapLeft_eq_add_one_of_split
                  holdConnected hnew
              have hcountInt :
                  ((system.swapLeft
                      first second).componentCount : ℤ) =
                    (system.componentCount : ℤ) + 1 := by
                exact_mod_cast hcount
              simp [applySwapInstruction, swapEffect,
                hold, hnew, SwapEffect.delta]
              exact hcountInt
            · have hnewConnected :
                  (system.swapLeft
                    first second).Connected
                      first second :=
                Classical.byContradiction
                  (fun h => hnew h)
              have hcount :=
                system.componentCount_swapLeft_eq_of_connected
                  holdConnected hnewConnected
              simp [applySwapInstruction, swapEffect,
                hold, hnew, SwapEffect.delta]
              exact hcount
      | right =>
          by_cases hold :
              ¬ system.Connected first second
          · have hcount :=
              system.componentCount_swapRight_add_one_of_not_connected
                hold
            have hcountInt :
                ((system.swapRight
                    first second).componentCount : ℤ) + 1 =
                  (system.componentCount : ℤ) := by
              exact_mod_cast hcount
            simp [applySwapInstruction, swapEffect,
              hold, SwapEffect.delta]
            omega
          · have holdConnected :
                system.Connected first second :=
              Classical.byContradiction
                (fun h => hold h)
            by_cases hnew :
                ¬ (system.swapRight
                    first second).Connected
                      first second
            · have hcount :=
                system.componentCount_swapRight_eq_add_one_of_split
                  holdConnected hnew
              have hcountInt :
                  ((system.swapRight
                      first second).componentCount : ℤ) =
                    (system.componentCount : ℤ) + 1 := by
                exact_mod_cast hcount
              simp [applySwapInstruction, swapEffect,
                hold, hnew, SwapEffect.delta]
              exact hcountInt
            · have hnewConnected :
                  (system.swapRight
                    first second).Connected
                      first second :=
                Classical.byContradiction
                  (fun h => hnew h)
              have hcount :=
                system.componentCount_swapRight_eq_of_connected
                  holdConnected hnewConnected
              simp [applySwapInstruction, swapEffect,
                hold, hnew, SwapEffect.delta]
              exact hcount

/-- Apply a list of tagged swaps in list order. -/
def applySwapTrace [DecidableEq α] :
    List (SwapInstruction α) →
      PermutationSystem α →
        PermutationSystem α
  | [], system => system
  | instruction :: remaining, system =>
      applySwapTrace remaining
        (applySwapInstruction instruction system)

/-- Applying concatenated traces is literal sequential composition: the
left-hand list acts first and the right-hand list acts on its result. -/
theorem applySwapTrace_append
    [DecidableEq α]
    (first second :
      List (SwapInstruction α))
    (system : PermutationSystem α) :
    applySwapTrace (first ++ second) system =
      applySwapTrace second
        (applySwapTrace first system) := by
  induction first generalizing system with
  | nil =>
      rfl
  | cons instruction remaining
      inductionHypothesis =>
      change
        applySwapTrace
            (remaining ++ second)
            (applySwapInstruction
              instruction system) =
          applySwapTrace second
            (applySwapTrace remaining
              (applySwapInstruction
                instruction system))
      exact
        inductionHypothesis
          (applySwapInstruction
            instruction system)

/-- Sum the signed effects at the successive intermediate systems. -/
noncomputable def swapTraceDelta
    [Fintype α] [DecidableEq α] :
    List (SwapInstruction α) →
      PermutationSystem α → ℤ
  | [], _ => 0
  | instruction :: remaining, system =>
      (swapEffect instruction system).delta +
        swapTraceDelta remaining
          (applySwapInstruction instruction system)

/-- Exact signed component-count equation for a sequential tagged trace. -/
theorem componentCount_applySwapTrace
    [Fintype α] [DecidableEq α]
    (instructions : List (SwapInstruction α))
    (system : PermutationSystem α) :
    ((applySwapTrace
        instructions system).componentCount : ℤ) =
      (system.componentCount : ℤ) +
        swapTraceDelta instructions system := by
  induction instructions generalizing system with
  | nil =>
      rfl
  | cons instruction remaining inductionHypothesis =>
      change
        ((applySwapTrace remaining
          (applySwapInstruction
            instruction system)).componentCount : ℤ) =
          (system.componentCount : ℤ) +
            ((swapEffect instruction system).delta +
              swapTraceDelta remaining
                (applySwapInstruction
                  instruction system))
      rw [inductionHypothesis]
      rw [componentCount_applySwapInstruction]
      ring

end Undec.Core.Holant.Source.PermutationSystem
