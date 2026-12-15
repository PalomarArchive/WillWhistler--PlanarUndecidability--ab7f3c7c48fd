module

public import Undec.Core.Holant.Problem.CountingTM2BoundaryStepCircuit

/-!
# Width-independent sizes of symbolic TM2 primitives

The lookup tables in a fixed finite machine have constant cardinality.
These bounds depend on the largest input formula, the machine's finite
state set, and a target stack's finite reachable alphabet. They do not
depend on the public tableau width or the temporary working capacity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicSizePrimitives

open scoped Classical
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl
open Undec.Core.Holant.Problem.TM2SymbolicPeek

/-- Every coordinate formula of a symbolic configuration has size at
most `limit`. -/
def SizeLe (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs) : Prop :=
  ∀ bit, (symbolic bit).size ≤ limit

/-- A conservative bound after one finite-state lookup. The first
summand covers unchanged coordinates. -/
noncomputable def stateBound (tm : Turing.FinTM2)
    (limit : ℕ) : ℕ :=
  letI : Fintype tm.σ := tm.σFin
  limit + 1 + (max 1 limit + 4) * Fintype.card tm.σ

/-- A conservative bound after one lookup of state and stack top. -/
noncomputable def readBound (tm : Turing.FinTM2)
    (target : tm.K) (limit : ℕ) : ℕ :=
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  limit + 1 +
    (max 1 (limit + limit + 1) + 4) *
      (Fintype.card tm.σ *
        Fintype.card (Option (ReachableStackSymbol tm target)))

private theorem stateLookup_size_le
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    {B : Type*} [DecidableEq B]
    (function : tm.σ → B) (target : B) :
    (letI : Fintype tm.σ := tm.σFin
     symbolicLookup function target
       (stateSignal symbolic)).size ≤ stateBound tm limit := by
  letI : Fintype tm.σ := tm.σFin
  have hlookup := symbolicLookup_size_le function target
    (stateSignal symbolic) limit (by
      intro state
      exact hsize (.inr (.inl state)))
  unfold stateBound
  omega

private theorem readLookup_size_le
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (hpositive : 0 < capacity) (target : tm.K)
    {B : Type*} [DecidableEq B]
    (function : tm.σ ×
      Option (ReachableStackSymbol tm target) → B)
    (value : B) :
    (letI : Fintype tm.σ := tm.σFin
     letI : Fintype (ReachableStackSymbol tm target) :=
       reachableStackSymbolFintype tm target
     symbolicLookupPair function value
       (stateSignal symbolic)
       (topSignal symbolic hpositive target)).size ≤
      readBound tm target limit := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  have hlookup := symbolicLookupPair_size_le function value
    (stateSignal symbolic)
    (topSignal symbolic hpositive target)
    limit limit
    (by intro state
        exact hsize (.inr (.inl state)))
    (by intro candidate
        exact hsize (.inr (.inr
          ⟨target, ⟨0, hpositive⟩, candidate⟩)))
  unfold readBound
  omega

theorem size_load
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (update : tm.σ → tm.σ) :
    SizeLe tm capacity inputs (stateBound tm limit)
      (load tm capacity inputs symbolic update) := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).size ≤ stateBound tm limit
      exact (hsize _).trans (by unfold stateBound; omega)
  | inr other =>
      cases other with
      | inl state =>
          change (symbolicLookup update state
            (stateSignal symbolic)).size ≤ stateBound tm limit
          exact stateLookup_size_le tm capacity inputs limit
            symbolic hsize update state
      | inr stackBit =>
          change (symbolic (.inr (.inr stackBit))).size ≤
            stateBound tm limit
          exact (hsize _).trans (by unfold stateBound; omega)

theorem size_push
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (target : tm.K)
    (write : tm.σ → ReachableStackSymbol tm target) :
    SizeLe tm capacity inputs (stateBound tm limit)
      (Undec.Core.Holant.Problem.TM2SymbolicPush.push
        tm capacity inputs symbolic target write) := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).size ≤ stateBound tm limit
      exact (hsize _).trans (by unfold stateBound; omega)
  | inr other =>
      cases other with
      | inl state =>
          change (symbolic (.inr (.inl state))).size ≤
            stateBound tm limit
          exact (hsize _).trans (by unfold stateBound; omega)
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hzero : index.val = 0
            · simp only [Undec.Core.Holant.Problem.TM2SymbolicPush.push,
                hzero]
              change (symbolicLookup
                (fun state => some (write state)) candidate
                (stateSignal symbolic)).size ≤ stateBound tm limit
              exact stateLookup_size_le tm capacity inputs limit
                symbolic hsize _ candidate
            · simp only [Undec.Core.Holant.Problem.TM2SymbolicPush.push,
                hzero]
              exact (hsize _).trans (by unfold stateBound; omega)
          · simp only [Undec.Core.Holant.Problem.TM2SymbolicPush.push,
              hk]
            exact (hsize _).trans (by unfold stateBound; omega)

theorem size_peek
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    SizeLe tm capacity inputs (readBound tm target limit)
      (TM2SymbolicPeek.peek tm capacity inputs hpositive
        symbolic target read) := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).size ≤
        readBound tm target limit
      exact (hsize _).trans (by unfold readBound; omega)
  | inr other =>
      cases other with
      | inl state =>
          change (symbolicLookupPair
            (finiteRead tm target read) state
            (stateSignal symbolic)
            (topSignal symbolic hpositive target)).size ≤
              readBound tm target limit
          exact readLookup_size_le tm capacity inputs limit
            symbolic hsize hpositive target _ state
      | inr stackBit =>
          change (symbolic (.inr (.inr stackBit))).size ≤
            readBound tm target limit
          exact (hsize _).trans (by unfold readBound; omega)

theorem size_pop
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    SizeLe tm capacity inputs (readBound tm target limit)
      (Undec.Core.Holant.Problem.TM2SymbolicPop.pop
        tm capacity inputs hpositive symbolic target read) := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).size ≤
        readBound tm target limit
      exact (hsize _).trans (by unfold readBound; omega)
  | inr other =>
      cases other with
      | inl state =>
          change (symbolicLookupPair
            (finiteRead tm target read) state
            (stateSignal symbolic)
            (topSignal symbolic hpositive target)).size ≤
              readBound tm target limit
          exact readLookup_size_le tm capacity inputs limit
            symbolic hsize hpositive target _ state
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hnext : index.val + 1 < capacity
            · simp only [Undec.Core.Holant.Problem.TM2SymbolicPop.pop,
                hnext]
              exact (hsize _).trans (by unfold readBound; omega)
            · simp only [Undec.Core.Holant.Problem.TM2SymbolicPop.pop,
                hnext]
              by_cases hblank : none = candidate <;>
                simp [hblank, BooleanExpression.size,
                  readBound] <;> omega
          · simp only [Undec.Core.Holant.Problem.TM2SymbolicPop.pop,
              hk]
            exact (hsize _).trans (by unfold readBound; omega)

end Undec.Core.Holant.Problem.TM2SymbolicSizePrimitives
