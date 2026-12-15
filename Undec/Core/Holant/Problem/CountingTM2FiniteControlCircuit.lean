module

public import Undec.Core.Holant.Problem.CountingTM2FiniteBitCoding
public import Undec.Core.Holant.Problem.CountingBooleanExpressionFiniteLookup

/-!
# Boolean circuits for finite TM2 control-state functions

The bounded configuration code is one-hot on its finite control state.
The finite-table expression compiler therefore realizes every fixed
function of that state, with a constant gate count independent of
tableau width. This is one component of a future whole-step circuit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2FiniteControlCircuit

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.BooleanExpression

/-- Wire number of a tagged field bit in the standard `Fin n` vector. -/
noncomputable def wire
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  exact (Fintype.equivFin _) bit

theorem bitVector_wire
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (bit : BitIndex tm width) :
    bitVector tm width cfg (wire tm width bit) =
      bits tm width cfg bit := by
  simp [wire, bitVector]

/-- Input wire for one candidate internal state. -/
noncomputable def stateWire
    (tm : Turing.FinTM2) (width : ℕ) (state : tm.σ) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inl state))

theorem stateWire_oneHot
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (state : tm.σ) :
    bitVector tm width cfg (stateWire tm width state) =
      decide (cfg.val.var = state) := by
  simpa [stateWire, bits] using
    (bitVector_wire tm width cfg
      (Sum.inr (Sum.inl state) : BitIndex tm width))

/-- Boolean expression for one output bit of a fixed function on the
machine's finite internal state. -/
noncomputable def stateFunctionBit
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) := by
  letI : Fintype tm.σ := tm.σFin
  exact finiteLookup function target (stateWire tm width)

/-- On the actual physical configuration code, the expression is the
exact output bit of the finite state function. -/
theorem stateFunctionBit_eval
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output)
    (cfg : BoundedCfg tm width) :
    (stateFunctionBit tm width function target).eval
        (bitVector tm width cfg) =
      decide (function cfg.val.var = target) := by
  letI : Fintype tm.σ := tm.σFin
  letI : DecidableEq tm.σ := Classical.decEq _
  exact finiteLookup_eval function target
    (stateWire tm width) cfg.val.var
    (bitVector tm width cfg)
    (stateWire_oneHot tm width cfg)

/-- The compiled gate count for a fixed finite state function is
constant as the tableau width varies. -/
theorem stateFunctionBit_size
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output) :
    (stateFunctionBit tm width function target).size =
      1 + 5 * @Fintype.card tm.σ tm.σFin := by
  letI : Fintype tm.σ := tm.σFin
  exact finiteLookup_size function target (stateWire tm width)

/-- The actual sequential circuit for one finite state-function bit. -/
noncomputable def stateFunctionCircuit
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output) :
    Σ gates : ℕ,
      Undec.Core.Holant.Problem.SequentialBooleanCircuit
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width)) gates :=
  (stateFunctionBit tm width function target).closedCircuit

theorem stateFunctionCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output)
    (cfg : BoundedCfg tm width) :
    (stateFunctionCircuit tm width function target).2.eval
        (bitVector tm width cfg) =
      decide (function cfg.val.var = target) := by
  rw [stateFunctionCircuit, closedCircuit_correct]
  exact stateFunctionBit_eval tm width function target cfg

theorem stateFunctionCircuit_gateCount
    (tm : Turing.FinTM2) (width : ℕ)
    {Output : Type*} [DecidableEq Output]
    (function : tm.σ → Output) (target : Output) :
    (stateFunctionCircuit tm width function target).1 =
      2 + 5 * @Fintype.card tm.σ tm.σFin := by
  rw [stateFunctionCircuit, closedCircuit_gateCount,
    stateFunctionBit_size]
  omega

/-- One-hot input wire for a candidate symbol at the top of a fixed
physical stack. The positive-width hypothesis supplies slot zero. -/
noncomputable def topWire
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K)
    (candidate : Option (ReachableStackSymbol tm k)) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inr ⟨k, ⟨0, hwidth⟩, candidate⟩))

theorem topWire_oneHot
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (cfg : BoundedCfg tm width) (k : tm.K)
    (candidate : Option (ReachableStackSymbol tm k)) :
    bitVector tm width cfg (topWire tm width hwidth k candidate) =
      decide (slot tm width cfg k ⟨0, hwidth⟩ = candidate) := by
  simpa [topWire, bits] using
    (bitVector_wire tm width cfg
      (Sum.inr (Sum.inr ⟨k, ⟨0, hwidth⟩, candidate⟩) :
        BitIndex tm width))

/-- One output bit of a fixed function of the finite internal state
and one separately one-hot encoded stack top. -/
noncomputable def stateTopFunctionBit
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm k) :=
    reachableStackSymbolFintype tm k
  exact finiteLookupPair function target
    (stateWire tm width) (topWire tm width hwidth k)

theorem stateTopFunctionBit_eval
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) (cfg : BoundedCfg tm width) :
    (stateTopFunctionBit tm width hwidth k function target).eval
        (bitVector tm width cfg) =
      decide (function
        (cfg.val.var, slot tm width cfg k ⟨0, hwidth⟩) = target) := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm k) :=
    reachableStackSymbolFintype tm k
  exact finiteLookupPair_eval function target
    (stateWire tm width) (topWire tm width hwidth k)
    cfg.val.var (slot tm width cfg k ⟨0, hwidth⟩)
    (bitVector tm width cfg)
    (stateWire_oneHot tm width cfg)
    (topWire_oneHot tm width hwidth cfg k)

theorem stateTopFunctionBit_size_le
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) :
    (stateTopFunctionBit tm width hwidth k function target).size ≤
      1 + 7 *
        (@Fintype.card tm.σ tm.σFin *
          @Fintype.card (Option (ReachableStackSymbol tm k))
            (by letI := reachableStackSymbolFintype tm k
                infer_instance)) := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm k) :=
    reachableStackSymbolFintype tm k
  exact finiteLookupPair_size_le function target
    (stateWire tm width) (topWire tm width hwidth k)

/-- Actual sequential circuit for a fixed finite state/top function. -/
noncomputable def stateTopFunctionCircuit
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) :
    Σ gates : ℕ,
      Undec.Core.Holant.Problem.SequentialBooleanCircuit
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width)) gates :=
  (stateTopFunctionBit tm width hwidth k function target).closedCircuit

theorem stateTopFunctionCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) (cfg : BoundedCfg tm width) :
    (stateTopFunctionCircuit tm width hwidth k function target).2.eval
        (bitVector tm width cfg) =
      decide (function
        (cfg.val.var, slot tm width cfg k ⟨0, hwidth⟩) = target) := by
  rw [stateTopFunctionCircuit, closedCircuit_correct]
  exact stateTopFunctionBit_eval tm width hwidth k
    function target cfg

theorem stateTopFunctionCircuit_gateCount_le
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K) {Output : Type*} [DecidableEq Output]
    (function : tm.σ × Option (ReachableStackSymbol tm k) → Output)
    (target : Output) :
    (stateTopFunctionCircuit tm width hwidth k function target).1 ≤
      2 + 7 *
        (@Fintype.card tm.σ tm.σFin *
          @Fintype.card (Option (ReachableStackSymbol tm k))
            (by letI := reachableStackSymbolFintype tm k
                infer_instance)) := by
  have hsize := stateTopFunctionBit_size_le tm width hwidth
    k function target
  rw [stateTopFunctionCircuit, closedCircuit_gateCount]
  omega

end Undec.Core.Holant.Problem.TM2FiniteControlCircuit
