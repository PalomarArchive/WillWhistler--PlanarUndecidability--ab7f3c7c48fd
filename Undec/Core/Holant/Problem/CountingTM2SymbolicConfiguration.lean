module

public import Undec.Core.Holant.Problem.CountingTM2WorkingBufferInput
public import Undec.Core.Holant.Problem.CountingBooleanExpressionSymbolicLookup

/-!
# Symbolic Boolean representation of a bounded TM2 configuration

Each finite one-hot configuration bit is represented by a Boolean
expression over the public step-boundary row. The `Realizes` relation
ties this symbolic representation to an actual bounded physical
configuration. The initial representation uses only public wires and
constant blanks; finite control-state updates compose by the verified
symbolic lookup table.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicConfiguration

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.TM2WorkingBufferInput
open Undec.Core.Holant.Problem.BooleanExpression

/-- One Boolean expression for every one-hot field bit. -/
abbrev SymbolicCfg (tm : Turing.FinTM2)
    (capacity inputs : ℕ) :=
  BitIndex tm capacity → BooleanExpression inputs

/-- Exact meaning of a symbolic configuration on one input bit vector. -/
def Realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool) : Prop :=
  ∀ bit, (symbolic bit).eval input = bits tm capacity cfg bit

/-- Initial expressions for a public width-W row in a larger working
buffer. Labels and state read their public input wires; extra stack
cells are constant blanks. -/
noncomputable def fromPublicRow
    (tm : Turing.FinTM2) (width capacity : ℕ) :
    SymbolicCfg tm capacity
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  fun bit =>
    match bit with
    | .inl label => .input (wire tm width (.inl label))
    | .inr (.inl state) =>
        .input (wire tm width (.inr (.inl state)))
    | .inr (.inr ⟨k, index, candidate⟩) =>
        extendedStackBit tm width capacity k index candidate

theorem fromPublicRow_realizes
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width) :
    Realizes tm capacity _
      (fromPublicRow tm width capacity)
      (widenCfg tm width capacity hcapacity cfg)
      (bitVector tm width cfg) := by
  intro bit
  cases bit with
  | inl label =>
      change
        bitVector tm width cfg
            (wire tm width (.inl label)) =
          bits tm capacity
            (widenCfg tm width capacity hcapacity cfg)
            (.inl label)
      calc
        _ = bits tm width cfg (.inl label) :=
          bitVector_wire tm width cfg (.inl label)
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          change
            bitVector tm width cfg
                (wire tm width (.inr (.inl state))) =
              bits tm capacity
                (widenCfg tm width capacity hcapacity cfg)
                (.inr (.inl state))
          calc
            _ = bits tm width cfg (.inr (.inl state)) :=
              bitVector_wire tm width cfg (.inr (.inl state))
            _ = _ := by rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          change
            (extendedStackBit tm width capacity k index candidate).eval
                (bitVector tm width cfg) =
              bits tm capacity
                (widenCfg tm width capacity hcapacity cfg)
                (.inr (.inr ⟨k, index, candidate⟩))
          calc
            _ = bitVector tm capacity
                  (widenCfg tm width capacity hcapacity cfg)
                  (stackWire tm capacity k index candidate) :=
              extendedStackBit_eval tm width capacity
                hcapacity cfg k index candidate
            _ = _ := by
              simpa [stackWire] using
                (bitVector_wire tm capacity
                  (widenCfg tm width capacity hcapacity cfg)
                  (.inr (.inr ⟨k, index, candidate⟩)))

/-- The symbolic one-hot signal for one internal state. -/
def stateSignal
    {tm : Turing.FinTM2} {capacity inputs : ℕ}
    (symbolic : SymbolicCfg tm capacity inputs)
    (state : tm.σ) : BooleanExpression inputs :=
  symbolic (.inr (.inl state))

theorem stateSignal_oneHot
    {tm : Turing.FinTM2} {capacity inputs : ℕ}
    {symbolic : SymbolicCfg tm capacity inputs}
    {cfg : BoundedCfg tm capacity}
    {input : Fin inputs → Bool}
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (state : tm.σ) :
    (stateSignal symbolic state).eval input =
      decide (cfg.val.var = state) := by
  simpa [stateSignal, bits] using
    hreal (Sum.inr (Sum.inl state) : BitIndex tm capacity)

/-- Change only the internal state of a bounded physical
configuration. -/
def loadCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity)
    (update : tm.σ → tm.σ) : BoundedCfg tm capacity :=
  ⟨{cfg.val with var := update cfg.val.var},
    cfg.property.1, cfg.property.2⟩

theorem typedStack_loadCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity)
    (update : tm.σ → tm.σ) (k : tm.K) :
    typedStack tm capacity (loadCfg tm capacity cfg update) k =
      typedStack tm capacity cfg k := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values,
    Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values]
  rfl

/-- Symbolic lookup for an internal-state `load` operation. -/
noncomputable def load
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (update : tm.σ → tm.σ) :
    SymbolicCfg tm capacity inputs := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label => exact symbolic (.inl label)
  | inr other =>
      cases other with
      | inl state =>
          exact symbolicLookup update state (stateSignal symbolic)
      | inr stackBit =>
          exact symbolic (.inr (.inr stackBit))

theorem load_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (update : tm.σ → tm.σ) :
    Realizes tm capacity inputs
      (load tm capacity inputs symbolic update)
      (loadCfg tm capacity cfg update) input := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).eval input =
        bits tm capacity (loadCfg tm capacity cfg update)
          (.inl label)
      calc
        _ = bits tm capacity cfg (.inl label) :=
          hreal (.inl label)
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          have hlookup := symbolicLookup_eval update state
            (stateSignal symbolic) cfg.val.var input
            (stateSignal_oneHot hreal)
          change
            (symbolicLookup update state
              (stateSignal symbolic)).eval input =
              bits tm capacity (loadCfg tm capacity cfg update)
                (.inr (.inl state))
          calc
            _ = decide (update cfg.val.var = state) := hlookup
            _ = _ := by rfl
      | inr stackBit =>
          rcases stackBit with ⟨k, index, candidate⟩
          change (symbolic (.inr (.inr
              ⟨k, index, candidate⟩))).eval input =
            bits tm capacity (loadCfg tm capacity cfg update)
              (.inr (.inr ⟨k, index, candidate⟩))
          calc
            _ = bits tm capacity cfg
                  (.inr (.inr ⟨k, index, candidate⟩)) :=
              hreal (.inr (.inr ⟨k, index, candidate⟩))
            _ = _ := by
              have hslot :
                  slot tm capacity cfg k index =
                    slot tm capacity
                      (loadCfg tm capacity cfg update) k index := by
                rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
                  typedStack_loadCfg]
              change decide (slot tm capacity cfg k index =
                  candidate) =
                decide (slot tm capacity
                  (loadCfg tm capacity cfg update) k index =
                    candidate)
              rw [hslot]

end Undec.Core.Holant.Problem.TM2SymbolicConfiguration
