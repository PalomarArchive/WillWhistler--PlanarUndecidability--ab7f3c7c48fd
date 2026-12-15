module

public import Undec.Core.Holant.Source.GeneratedComponentTrace

/-!
# Embedding finite permutation traces

An interface surgery is first proved on its small displayed carrier and is
then used inside a larger map carrier.  This module provides that transport
without pretending that the small carrier covers the large one.

The declarations are deliberately one-way:

* a swap instruction is mapped through an injective point map;
* left-generator semiconjugacy survives every mapped instruction and trace;
* a small same-cycle witness maps to a same-cycle witness in the large
  permutation.

No orbit count, component count, Euler characteristic, map, diagram,
surface, or substitution notion appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace Permutation

variable {α β : Type*}

/-- An injective semiconjugacy maps a finite source-permutation cycle into
one target-permutation cycle.  Surjectivity onto the target carrier is not
required. -/
theorem sameCycle_map_of_semiconj
    [Finite α]
    (embedding : α ↪ β)
    (source : Equiv.Perm α)
    (target : Equiv.Perm β)
    (hsemiconj :
      Function.Semiconj embedding source target)
    {first second : α}
    (hsame :
      source.SameCycle first second) :
    target.SameCycle
      (embedding first) (embedding second) := by
  rcases hsame.exists_nat_pow_eq with
    ⟨power, hpower⟩
  have hpow :
      ∀ exponent : ℕ, ∀ point : α,
        embedding ((source ^ exponent) point) =
          (target ^ exponent) (embedding point) := by
    intro exponent
    induction exponent with
    | zero =>
        intro point
        rfl
    | succ exponent inductionHypothesis =>
        intro point
        simp only [pow_succ,
          Equiv.Perm.mul_apply]
        rw [inductionHypothesis,
          hsemiconj]
  refine ⟨(power : ℤ), ?_⟩
  rw [zpow_natCast]
  calc
    (target ^ power) (embedding first) =
        embedding ((source ^ power) first) :=
      (hpow power first).symm
    _ = embedding second :=
      congrArg embedding hpower

end Permutation

namespace PermutationSystem

variable {α β : Type*}

/-- Map the two endpoints of a tagged swap instruction through an
embedding, retaining the selected generator side. -/
def SwapInstruction.map
    (embedding : α ↪ β)
    (instruction : SwapInstruction α) :
    SwapInstruction β where
  side := instruction.side
  first := embedding instruction.first
  second := embedding instruction.second

@[simp]
theorem SwapInstruction.map_side
    (embedding : α ↪ β)
    (instruction : SwapInstruction α) :
    (instruction.map embedding).side =
      instruction.side :=
  rfl

@[simp]
theorem SwapInstruction.map_first
    (embedding : α ↪ β)
    (instruction : SwapInstruction α) :
    (instruction.map embedding).first =
      embedding instruction.first :=
  rfl

@[simp]
theorem SwapInstruction.map_second
    (embedding : α ↪ β)
    (instruction : SwapInstruction α) :
    (instruction.map embedding).second =
      embedding instruction.second :=
  rfl

/-- Map a complete tagged swap trace pointwise through an embedding. -/
def mapSwapTrace
    (embedding : α ↪ β)
    (instructions :
      List (SwapInstruction α)) :
    List (SwapInstruction β) :=
  instructions.map
    (SwapInstruction.map embedding)

@[simp]
theorem mapSwapTrace_nil
    (embedding : α ↪ β) :
    mapSwapTrace embedding [] = [] :=
  rfl

@[simp]
theorem mapSwapTrace_cons
    (embedding : α ↪ β)
    (instruction : SwapInstruction α)
    (remaining :
      List (SwapInstruction α)) :
    mapSwapTrace embedding
        (instruction :: remaining) =
      instruction.map embedding ::
        mapSwapTrace embedding remaining :=
  rfl

/-- Mapping one instruction preserves a semiconjugacy between the current
left generators.  A right-generator instruction leaves both left
generators unchanged; a left instruction uses injectivity to transport the
displayed transposition. -/
theorem applySwapInstruction_left_semiconj
    [DecidableEq α] [DecidableEq β]
    (embedding : α ↪ β)
    (instruction : SwapInstruction α)
    (source : PermutationSystem α)
    (target : PermutationSystem β)
    (hsemiconj :
      Function.Semiconj
        embedding source.left target.left) :
    Function.Semiconj embedding
      (applySwapInstruction
        instruction source).left
      (applySwapInstruction
        (instruction.map embedding)
        target).left := by
  intro point
  cases instruction with
  | mk side first second =>
      cases side with
      | left =>
          simp only [applySwapInstruction,
            SwapInstruction.map,
            swapLeft_left,
            Equiv.Perm.mul_apply]
          rw [
            embedding.injective.map_swap,
            hsemiconj]
      | right =>
          simpa [applySwapInstruction,
            SwapInstruction.map] using
            hsemiconj point

/-- Mapping a complete trace preserves left-generator semiconjugacy at the
actual pair of systems produced by every preceding instruction. -/
theorem applySwapTrace_left_semiconj
    [DecidableEq α] [DecidableEq β]
    (embedding : α ↪ β)
    (instructions :
      List (SwapInstruction α))
    (source : PermutationSystem α)
    (target : PermutationSystem β)
    (hsemiconj :
      Function.Semiconj
        embedding source.left target.left) :
    Function.Semiconj embedding
      (applySwapTrace
        instructions source).left
      (applySwapTrace
        (mapSwapTrace embedding instructions)
        target).left := by
  induction instructions generalizing
      source target with
  | nil =>
      exact hsemiconj
  | cons instruction remaining
      inductionHypothesis =>
      exact
        inductionHypothesis
          (applySwapInstruction
            instruction source)
          (applySwapInstruction
            (instruction.map embedding)
            target)
          (applySwapInstruction_left_semiconj
            embedding instruction
            source target hsemiconj)

end PermutationSystem

end Undec.Core.Holant.Source
