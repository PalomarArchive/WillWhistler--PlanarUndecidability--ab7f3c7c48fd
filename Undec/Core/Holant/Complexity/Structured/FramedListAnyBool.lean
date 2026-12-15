module

public import Undec.Core.Holant.Complexity.Structured.FramedListAllBool

/-!
# Standard-TM2 disjunction over a framed Boolean list

The accumulator is one bit at every prefix, so the existing threaded
list host gives a constant-size state bound. The physical list frame
pays for the number of scanned entries.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "B" => boolBitEncoding
local notation "BL" => listBitEncoding B

noncomputable def orBoolProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain (prodBitEncoding B B) B
    (fun pair => pair.1 || pair.2)

@[simp] theorem orBoolProgram_run (first second : Bool) :
    orBoolProgram.run (first, second) = (first || second) := rfl

/-- Space for the Boolean fold accumulator is constant at every prefix. -/
theorem orBool_prefixBound :
    IntermediateStateSizeBound B B orBoolProgram.run
      (Undec.Core.Holant.Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  simp only [boolBitEncoding_size,
    Undec.Core.Holant.Complexity.monomialMajorant_eval,
    pow_one]
  omega

/-- Physical disjunction over a complete framed Boolean list. -/
noncomputable def anyBoolFramedListProgram :
    Program (List Bool) Bool BL B := by
  let initial : Program (List Bool) Bool BL B :=
    constant BL B false
  let entries : Program (List Bool) (List Bool) BL BL :=
    Program.identity BL
  exact (threadedListFold B B orBoolProgram 1 1
    orBool_prefixBound).comp (initial.fanout entries)

@[simp] theorem anyBoolFramedListProgram_run
    (values : List Bool) :
    anyBoolFramedListProgram.run values =
      values.foldl (fun accumulator value =>
        accumulator || value) false := rfl

theorem anyBoolFramedListProgram_eq_true_iff
    (values : List Bool) :
    anyBoolFramedListProgram.run values = true ↔
      ∃ value ∈ values, value = true := by
  rw [anyBoolFramedListProgram_run]
  have htrue (xs : List Bool) :
      xs.foldl (fun accumulator value => accumulator || value)
        true = true := by
    induction xs with
    | nil => rfl
    | cons value xs ih => simpa using ih
  induction values with
  | nil => simp
  | cons value values ih =>
      cases value
      · simpa [List.foldl_cons] using ih
      · simp [List.foldl_cons, htrue]

end Undec.Core.Holant.Complexity.Structured
