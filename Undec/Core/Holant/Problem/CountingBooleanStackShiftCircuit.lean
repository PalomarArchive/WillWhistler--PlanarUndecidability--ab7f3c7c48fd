module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionFiniteLookup

/-!
# Constant-size Boolean formulas for stack push and pop slots

The first `width` entries of a finite stack are encoded as optional
one-hot symbols. Pushing copies the preceding slot into each nonzero
slot; popping copies the following slot, with a blank final slot when
the original stack fits inside `width`. Each output bit is one input
wire or a constant, hence one expression node and two circuit gates
including the standard seed gate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanStackShiftCircuit

open Undec.Core.Holant.Problem.BooleanExpression
open scoped Classical

/-- First `width` stack slots, with `none` padding. -/
def paddedSlots {Symbol : Type*}
    (width : ℕ) (storage : List Symbol) :
    Fin width → Option Symbol :=
  fun index => storage[index.val]?

/-- An output bit of a pushed stack. -/
noncomputable def pushBit
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (written : Symbol) (index : Fin width)
    (candidate : Option Symbol) : BooleanExpression inputs :=
  if h : index.val = 0 then
    if some written = candidate then .trueExpr else .falseExpr
  else .input (wire ⟨index.val - 1, by omega⟩ candidate)

theorem pushBit_size
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (written : Symbol) (index : Fin width)
    (candidate : Option Symbol) :
    (pushBit wire written index candidate).size = 1 := by
  by_cases hindex : index.val = 0
  · by_cases hvalue : some written = candidate <;>
      simp [pushBit, hindex, hvalue, BooleanExpression.size]
  · simp [pushBit, hindex, BooleanExpression.size]

/-- A push copies the preceding stack slot, and the first slot is the
written symbol. No capacity premise is needed for these first `width`
output slots. -/
theorem pushBit_eval
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (storage : List Symbol) (written : Symbol)
    (index : Fin width) (candidate : Option Symbol)
    (input : Fin inputs → Bool)
    (honeHot : ∀ slot value,
      input (wire slot value) =
        decide (paddedSlots width storage slot = value)) :
    (pushBit wire written index candidate).eval input =
      decide (paddedSlots width (written :: storage) index =
        candidate) := by
  by_cases hindex : index.val = 0
  · by_cases hvalue : some written = candidate <;>
      simp [pushBit, hindex, hvalue, paddedSlots,
        BooleanExpression.eval]
  · have hprev : index.val - 1 < width := by omega
    have hshift :
        (written :: storage)[index.val]? =
          storage[index.val - 1]? := by
      cases hval : index.val with
      | zero => exact False.elim (hindex hval)
      | succ n => simp
    simp [pushBit, hindex, BooleanExpression.eval,
      honeHot ⟨index.val - 1, hprev⟩ candidate,
      paddedSlots, hshift]
    rfl

/-- An output bit of a popped stack. The last physical slot becomes
blank, since the original stack is within the width budget. -/
noncomputable def popBit
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (index : Fin width) (candidate : Option Symbol) :
    BooleanExpression inputs :=
  if hnext : index.val + 1 < width then
    .input (wire ⟨index.val + 1, hnext⟩ candidate)
  else if none = candidate then .trueExpr else .falseExpr

theorem popBit_size
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (index : Fin width) (candidate : Option Symbol) :
    (popBit wire index candidate).size = 1 := by
  by_cases hnext : index.val + 1 < width
  · simp [popBit, hnext, BooleanExpression.size]
  · by_cases hvalue : none = candidate <;>
      simp [popBit, hnext, hvalue, BooleanExpression.size]

/-- A pop shifts each slot upward. The last output slot is blank
because the old stack has at most `width` entries. -/
theorem popBit_eval
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (storage : List Symbol)
    (hwidth : storage.length ≤ width)
    (index : Fin width) (candidate : Option Symbol)
    (input : Fin inputs → Bool)
    (honeHot : ∀ slot value,
      input (wire slot value) =
        decide (paddedSlots width storage slot = value)) :
    (popBit wire index candidate).eval input =
      decide (paddedSlots width storage.tail index =
        candidate) := by
  by_cases hnext : index.val + 1 < width
  · have hshift :
        storage.tail[index.val]? = storage[index.val + 1]? := by
      cases storage <;> simp
    simp [popBit, hnext, BooleanExpression.eval,
      honeHot ⟨index.val + 1, hnext⟩ candidate,
      paddedSlots, hshift]
    rfl
  · have hlast : width = index.val + 1 := by omega
    have hblank : storage[index.val + 1]? = none :=
      List.getElem?_eq_none (by omega)
    have hshift :
        storage.tail[index.val]? = storage[index.val + 1]? := by
      cases storage <;> simp
    by_cases hvalue : none = candidate <;>
      simp [popBit, hnext, hvalue,
        BooleanExpression.eval, paddedSlots, hshift, hblank]

/-- Each pushed-slot formula compiles to two gates including the seed. -/
theorem pushBit_circuit_gateCount
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (written : Symbol) (index : Fin width)
    (candidate : Option Symbol) :
    (pushBit wire written index candidate).closedCircuit.1 = 2 := by
  rw [closedCircuit_gateCount, pushBit_size]

/-- Each popped-slot formula compiles to two gates including the seed. -/
theorem popBit_circuit_gateCount
    {Symbol : Type*} [DecidableEq Symbol]
    {inputs width : ℕ}
    (wire : Fin width → Option Symbol → Fin inputs)
    (index : Fin width) (candidate : Option Symbol) :
    (popBit wire index candidate).closedCircuit.1 = 2 := by
  rw [closedCircuit_gateCount, popBit_size]

end Undec.Core.Holant.Problem.BooleanStackShiftCircuit
