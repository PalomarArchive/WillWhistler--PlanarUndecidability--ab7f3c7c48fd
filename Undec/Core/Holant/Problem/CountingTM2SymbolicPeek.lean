module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicPush

/-!
# Symbolic physical TM2 peek

`peek` changes the finite internal state using the old stack top and
leaves every physical stack unchanged. The top symbol is taken from
the proved finite reachable alphabet, and its erasure agrees with the
`head?` supplied to Mathlib's actual TM2 instruction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicPeek

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.BooleanExpression

/-- Symbolic one-hot signal for one candidate value at the top of a
physical stack. -/
def topSignal
    {tm : Turing.FinTM2} {capacity inputs : ℕ}
    (symbolic : SymbolicCfg tm capacity inputs)
    (hpositive : 0 < capacity) (target : tm.K)
    (candidate : Option (ReachableStackSymbol tm target)) :
    BooleanExpression inputs :=
  symbolic (.inr (.inr ⟨target, ⟨0, hpositive⟩, candidate⟩))

theorem topSignal_oneHot
    {tm : Turing.FinTM2} {capacity inputs : ℕ}
    {symbolic : SymbolicCfg tm capacity inputs}
    {cfg : BoundedCfg tm capacity}
    {input : Fin inputs → Bool}
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (hpositive : 0 < capacity) (target : tm.K)
    (candidate : Option (ReachableStackSymbol tm target)) :
    (topSignal symbolic hpositive target candidate).eval input =
      decide (slot tm capacity cfg target ⟨0, hpositive⟩ =
        candidate) := by
  simpa [topSignal, bits] using
    hreal (.inr (.inr
      ⟨target, ⟨0, hpositive⟩, candidate⟩))

/-- Erasing the finite top symbol gives exactly the physical `head?`
read by Mathlib TM2. -/
theorem slot_zero_val_eq_head
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity)
    (hpositive : 0 < capacity) (target : tm.K) :
    (slot tm capacity cfg target ⟨0, hpositive⟩).map
        Subtype.val =
      (cfg.val.stk target).head? := by
  rw [List.head?_eq_getElem?]
  exact slot_val tm capacity cfg target ⟨0, hpositive⟩

/-- Restrict a physical state/top read function to the finite
reachable top-symbol alphabet. -/
def finiteRead
    (tm : Turing.FinTM2) (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    tm.σ × Option (ReachableStackSymbol tm target) → tm.σ :=
  fun pair => read pair.1 (pair.2.map Subtype.val)

/-- Actual physical configuration after one peek instruction. -/
def peekCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity) (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    BoundedCfg tm capacity :=
  loadCfg tm capacity cfg
    (fun state => read state (cfg.val.stk target).head?)

/-- Symbolic one-hot state update for a peek. -/
noncomputable def peek
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    SymbolicCfg tm capacity inputs := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label => exact symbolic (.inl label)
  | inr other =>
      cases other with
      | inl state =>
          exact symbolicLookupPair (finiteRead tm target read)
            state (stateSignal symbolic)
            (topSignal symbolic hpositive target)
      | inr stackBit =>
          exact symbolic (.inr (.inr stackBit))

theorem peek_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    Realizes tm capacity inputs
      (peek tm capacity inputs hpositive symbolic target read)
      (peekCfg tm capacity cfg target read) input := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).eval input =
        bits tm capacity (peekCfg tm capacity cfg target read)
          (.inl label)
      calc
        _ = bits tm capacity cfg (.inl label) := hreal (.inl label)
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          have hlookup := symbolicLookupPair_eval
            (finiteRead tm target read) state
            (stateSignal symbolic)
            (topSignal symbolic hpositive target)
            cfg.val.var (slot tm capacity cfg target
              ⟨0, hpositive⟩) input
            (stateSignal_oneHot hreal)
            (topSignal_oneHot hreal hpositive target)
          change
            (symbolicLookupPair (finiteRead tm target read)
              state (stateSignal symbolic)
              (topSignal symbolic hpositive target)).eval input =
            bits tm capacity (peekCfg tm capacity cfg target read)
              (.inr (.inl state))
          calc
            _ = decide (finiteRead tm target read
                  (cfg.val.var,
                    slot tm capacity cfg target
                      ⟨0, hpositive⟩) = state) := hlookup
            _ = _ := by
              rw [finiteRead, slot_zero_val_eq_head]
              rfl
      | inr stackBit =>
          rcases stackBit with ⟨k, index, candidate⟩
          change (symbolic (.inr (.inr
              ⟨k, index, candidate⟩))).eval input =
            bits tm capacity (peekCfg tm capacity cfg target read)
              (.inr (.inr ⟨k, index, candidate⟩))
          calc
            _ = bits tm capacity cfg
                  (.inr (.inr ⟨k, index, candidate⟩)) :=
              hreal (.inr (.inr ⟨k, index, candidate⟩))
            _ = _ := by
              have hslot :
                  slot tm capacity cfg k index =
                    slot tm capacity
                      (peekCfg tm capacity cfg target read)
                      k index := by
                rw [slot_eq_paddedSlots, slot_eq_paddedSlots]
                exact congrArg
                  (fun stack =>
                    BooleanStackShiftCircuit.paddedSlots capacity
                      stack index)
                  (typedStack_loadCfg tm capacity cfg
                    (fun state =>
                      read state (cfg.val.stk target).head?) k).symm
              change decide (slot tm capacity cfg k index =
                  candidate) =
                decide (slot tm capacity
                  (peekCfg tm capacity cfg target read)
                  k index = candidate)
              rw [hslot]

end Undec.Core.Holant.Problem.TM2SymbolicPeek
