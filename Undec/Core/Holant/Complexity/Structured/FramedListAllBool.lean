module

public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Standard-TM2 conjunction over a framed Boolean list

The accumulator is one bit at every prefix, so the generic threaded
list host has an unconditional constant-size state bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "B" => boolBitEncoding
local notation "BL" => (listBitEncoding B)

noncomputable def andBoolProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain (prodBitEncoding B B) B
    (fun pair => pair.1 && pair.2)

@[simp] theorem andBoolProgram_run (first second : Bool) :
    andBoolProgram.run (first, second) = (first && second) := rfl

private theorem andBool_prefixBound :
    IntermediateStateSizeBound B B andBoolProgram.run
      (Undec.Core.Holant.Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  simp only [boolBitEncoding_size,
    Undec.Core.Holant.Complexity.monomialMajorant_eval,
    pow_one]
  omega

/-- Physical conjunction over a complete framed Boolean list. -/
noncomputable def allBoolFramedListProgram :
    Program (List Bool) Bool BL B := by
  let initial : Program (List Bool) Bool BL B :=
    constant BL B true
  let entries : Program (List Bool) (List Bool) BL BL :=
    Program.identity BL
  exact (threadedListFold B B andBoolProgram 1 1
    (by exact andBool_prefixBound)).comp (initial.fanout entries)

@[simp] theorem allBoolFramedListProgram_run
    (values : List Bool) :
    allBoolFramedListProgram.run values =
      values.foldl (fun accumulator value =>
        accumulator && value) true := rfl

theorem allBoolFramedListProgram_eq_true_iff
    (values : List Bool) :
    allBoolFramedListProgram.run values = true ↔
      ∀ value ∈ values, value = true := by
  rw [allBoolFramedListProgram_run]
  have hfalse (xs : List Bool) :
      xs.foldl (fun accumulator value => accumulator && value)
        false = false := by
    induction xs with
    | nil => rfl
    | cons value xs ih => simpa using ih
  induction values with
  | nil => simp
  | cons value values ih =>
      simp only [List.foldl_cons, Bool.true_and,
        List.forall_mem_cons]
      cases value <;> simp [ih, hfalse]

end Undec.Core.Holant.Complexity.Structured
