module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicConfiguration

/-!
# Symbolic TM2 jump, halt, and branch control

The fixed program's label and internal state have finite one-hot
encodings. Symbolic finite lookup computes jump labels and branch
conditions; a pointwise Boolean conditional selects the executed
branch. All operations preserve the exact `Realizes` relation with
physical bounded configurations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicControl

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.BooleanExpression

/-- Change only the physical program label. -/
def relabelCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity)
    (newLabel : Option tm.Λ) : BoundedCfg tm capacity :=
  ⟨{cfg.val with l := newLabel},
    cfg.property.1, cfg.property.2⟩

theorem typedStack_relabelCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity)
    (newLabel : Option tm.Λ) (k : tm.K) :
    typedStack tm capacity
        (relabelCfg tm capacity cfg newLabel) k =
      typedStack tm capacity cfg k := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values,
    Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values]
  rfl

/-- Replace only the symbolic one-hot label bits. -/
noncomputable def relabel
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (newLabelSignal : Option tm.Λ → BooleanExpression inputs) :
    SymbolicCfg tm capacity inputs :=
  fun bit =>
    match bit with
    | .inl label => newLabelSignal label
    | other => symbolic other

theorem relabel_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (newLabel : Option tm.Λ)
    (newLabelSignal : Option tm.Λ → BooleanExpression inputs)
    (hlabel : ∀ label,
      (newLabelSignal label).eval input =
        decide (newLabel = label)) :
    Realizes tm capacity inputs
      (relabel tm capacity inputs symbolic newLabelSignal)
      (relabelCfg tm capacity cfg newLabel) input := by
  intro bit
  cases bit with
  | inl label =>
      change (newLabelSignal label).eval input =
        bits tm capacity (relabelCfg tm capacity cfg newLabel)
          (.inl label)
      calc
        _ = decide (newLabel = label) := hlabel label
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          change (symbolic (.inr (.inl state))).eval input =
            bits tm capacity (relabelCfg tm capacity cfg newLabel)
              (.inr (.inl state))
          calc
            _ = bits tm capacity cfg (.inr (.inl state)) :=
              hreal (.inr (.inl state))
            _ = _ := by rfl
      | inr stackBit =>
          rcases stackBit with ⟨k, index, candidate⟩
          change (symbolic (.inr (.inr
              ⟨k, index, candidate⟩))).eval input =
            bits tm capacity (relabelCfg tm capacity cfg newLabel)
              (.inr (.inr ⟨k, index, candidate⟩))
          calc
            _ = bits tm capacity cfg
                  (.inr (.inr ⟨k, index, candidate⟩)) :=
              hreal (.inr (.inr ⟨k, index, candidate⟩))
            _ = _ := by
              have hslot :
                  slot tm capacity cfg k index =
                    slot tm capacity
                      (relabelCfg tm capacity cfg newLabel) k index := by
                rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
                  typedStack_relabelCfg]
              change decide (slot tm capacity cfg k index =
                  candidate) =
                decide (slot tm capacity
                  (relabelCfg tm capacity cfg newLabel) k index =
                    candidate)
              rw [hslot]

/-- One symbolic bit for a label chosen by a state-dependent jump. -/
noncomputable def gotoLabelSignal
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (jump : tm.σ → tm.Λ)
    (label : Option tm.Λ) : BooleanExpression inputs := by
  letI : Fintype tm.σ := tm.σFin
  exact symbolicLookup (fun state => some (jump state))
    label (stateSignal symbolic)

theorem gotoLabelSignal_eval
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (jump : tm.σ → tm.Λ) (label : Option tm.Λ) :
    (gotoLabelSignal tm capacity inputs symbolic jump label).eval
        input =
      decide (some (jump cfg.val.var) = label) := by
  letI : Fintype tm.σ := tm.σFin
  exact symbolicLookup_eval
    (fun state => some (jump state)) label
    (stateSignal symbolic) cfg.val.var input
    (stateSignal_oneHot hreal)

/-- A symbolic goto operation preserves the exact physical code. -/
theorem goto_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (jump : tm.σ → tm.Λ) :
    Realizes tm capacity inputs
      (relabel tm capacity inputs symbolic
        (gotoLabelSignal tm capacity inputs symbolic jump))
      (relabelCfg tm capacity cfg (some (jump cfg.val.var))) input := by
  apply relabel_realizes tm capacity inputs symbolic cfg input
    hreal (some (jump cfg.val.var))
    (gotoLabelSignal tm capacity inputs symbolic jump)
  exact gotoLabelSignal_eval tm capacity inputs symbolic cfg
    input hreal jump

/-- Constant symbolic label bits for halting. -/
noncomputable def haltLabelSignal
    (tm : Turing.FinTM2) (inputs : ℕ)
    (label : Option tm.Λ) : BooleanExpression inputs :=
  if none = label then .trueExpr else .falseExpr

theorem haltLabelSignal_eval
    (tm : Turing.FinTM2) (inputs : ℕ)
    (label : Option tm.Λ) (input : Fin inputs → Bool) :
    (haltLabelSignal tm inputs label).eval input =
      decide (none = label) := by
  by_cases h : none = label <;>
    simp [haltLabelSignal, h, BooleanExpression.eval]

theorem halt_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input) :
    Realizes tm capacity inputs
      (relabel tm capacity inputs symbolic
        (haltLabelSignal tm inputs))
      (relabelCfg tm capacity cfg none) input := by
  apply relabel_realizes tm capacity inputs symbolic cfg input
    hreal none (haltLabelSignal tm inputs)
  intro label
  exact haltLabelSignal_eval tm inputs label input

/-- Boolean expression selecting a branch from the current symbolic
finite internal state. -/
noncomputable def branchCondition
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (condition : tm.σ → Bool) : BooleanExpression inputs := by
  letI : Fintype tm.σ := tm.σFin
  exact symbolicLookup condition true (stateSignal symbolic)

theorem branchCondition_eval
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (condition : tm.σ → Bool) :
    (branchCondition tm capacity inputs symbolic condition).eval
        input = condition cfg.val.var := by
  letI : Fintype tm.σ := tm.σFin
  change (symbolicLookup condition true
    (stateSignal symbolic)).eval input = condition cfg.val.var
  have hlookup := symbolicLookup_eval condition true
    (stateSignal symbolic) cfg.val.var input
    (stateSignal_oneHot hreal)
  cases hcondition : condition cfg.val.var <;>
    simpa [hcondition] using hlookup

/-- Pointwise conditional selection between symbolic configurations. -/
noncomputable def select
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs) :
    SymbolicCfg tm capacity inputs :=
  fun bit => BooleanExpression.cond test (first bit) (second bit)

theorem select_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs)
    (firstCfg secondCfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hfirst : Realizes tm capacity inputs first firstCfg input)
    (hsecond : Realizes tm capacity inputs second secondCfg input) :
    Realizes tm capacity inputs
      (select tm capacity inputs test first second)
      (if test.eval input then firstCfg else secondCfg) input := by
  intro bit
  rw [select, BooleanExpression.eval_cond]
  cases htest : test.eval input with
  | false => simpa [htest] using hsecond bit
  | true => simpa [htest] using hfirst bit

/-- The selected true branch needs a correctness proof only for the
branch actually executed by the physical statement. -/
theorem select_realizes_true
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (htest : test.eval input = true)
    (hfirst : Realizes tm capacity inputs first cfg input) :
    Realizes tm capacity inputs
      (select tm capacity inputs test first second) cfg input := by
  intro bit
  rw [select, BooleanExpression.eval_cond, htest]
  exact hfirst bit

/-- The selected false branch likewise needs only its own semantic
proof. -/
theorem select_realizes_false
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (htest : test.eval input = false)
    (hsecond : Realizes tm capacity inputs second cfg input) :
    Realizes tm capacity inputs
      (select tm capacity inputs test first second) cfg input := by
  intro bit
  rw [select, BooleanExpression.eval_cond, htest]
  exact hsecond bit

end Undec.Core.Holant.Problem.TM2SymbolicControl
