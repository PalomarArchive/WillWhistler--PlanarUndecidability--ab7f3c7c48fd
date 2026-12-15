module

public import Undec.Core.Holant.Complexity.TM2.FramedListAppend.Definition

/-!
# Local equations for framed-list append

Every caller-visible stack projection, update, and one-step transition is
proved here before any recursive run or polynomial inequality.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListAppend

open Turing

@[simp]
theorem appendStacks_input
    (input outputReverse output : List Bool) :
    appendStacks input outputReverse output .input =
      input :=
  rfl

@[simp]
theorem appendStacks_outputReverse
    (input outputReverse output : List Bool) :
    appendStacks input outputReverse output
        .outputReverse =
      outputReverse :=
  rfl

@[simp]
theorem appendStacks_output
    (input outputReverse output : List Bool) :
    appendStacks input outputReverse output .output =
      output :=
  rfl

@[simp]
theorem appendStacks_update_input
    (input replacement outputReverse output :
      List Bool) :
    Function.update
        (appendStacks input outputReverse output)
        .input replacement =
      appendStacks replacement outputReverse output := by
  funext stack
  cases stack <;> simp [appendStacks]

@[simp]
theorem appendStacks_update_outputReverse
    (input outputReverse replacement output :
      List Bool) :
    Function.update
        (appendStacks input outputReverse output)
        .outputReverse replacement =
      appendStacks input replacement output := by
  funext stack
  cases stack <;> simp [appendStacks]

@[simp]
theorem appendStacks_update_output
    (input outputReverse output replacement :
      List Bool) :
    Function.update
        (appendStacks input outputReverse output)
        .output replacement =
      appendStacks input outputReverse replacement := by
  funext stack
  cases stack <;> simp [appendStacks]

/-- The standard initial configuration exposes the complete product word and
empty private stacks. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .firstToken none word [] [] := by
  unfold Turing.initList cfg appendStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- A leading zero in the product's first-component frame announces one
payload bit. -/
theorem step_firstToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining outputReverse output : List Bool) :
    machine.step
        (cfg .firstToken buffer
          (false :: bit :: remaining)
          outputReverse output) =
      some
        (cfg .firstPayload (some false)
          (bit :: remaining)
          outputReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- The product delimiter ends the first-component scan. -/
theorem step_firstToken_delimiter
    (buffer : State)
    (remaining outputReverse output : List Bool) :
    machine.step
        (cfg .firstToken buffer
          (true :: remaining)
          outputReverse output) =
      some
        (cfg .dropFinishOne (some true)
          remaining outputReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- One decoded first-component bit is pushed onto the reverse
accumulator. -/
theorem step_firstPayload
    (buffer : State)
    (bit : Bool)
    (remaining outputReverse output : List Bool) :
    machine.step
        (cfg .firstPayload buffer
          (bit :: remaining)
          outputReverse output) =
      some
        (cfg .firstToken (some bit)
          remaining (bit :: outputReverse)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- Drop the first reversed bit of the first list's final `11` token. -/
theorem step_dropFinishOne
    (buffer : State)
    (bit : Bool)
    (remaining input output : List Bool) :
    machine.step
        (cfg .dropFinishOne buffer input
          (bit :: remaining) output) =
      some
        (cfg .dropFinishTwo (some bit)
          input remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- Drop the second reversed bit of the first list's final `11` token. -/
theorem step_dropFinishTwo
    (buffer : State)
    (bit : Bool)
    (remaining input output : List Bool) :
    machine.step
        (cfg .dropFinishTwo buffer input
          (bit :: remaining) output) =
      some
        (cfg .second (some bit)
          input remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- One second-list bit is pushed above the reversed first-list body. -/
theorem step_second_cons
    (buffer : State)
    (bit : Bool)
    (remaining outputReverse output : List Bool) :
    machine.step
        (cfg .second buffer
          (bit :: remaining)
          outputReverse output) =
      some
        (cfg .second (some bit)
          remaining (bit :: outputReverse)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- Exhausting the second list begins final emission. -/
theorem step_second_nil
    (buffer : State)
    (outputReverse output : List Bool) :
    machine.step
        (cfg .second buffer []
          outputReverse output) =
      some
        (cfg .emit none []
          outputReverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- One accumulated bit is emitted in final physical order. -/
theorem step_emit_cons
    (buffer : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .emit buffer []
          (bit :: remaining) output) =
      some
        (cfg .emit (some bit) []
          remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, appendStacks]
  rfl

/-- An empty reverse accumulator halts at the standard endpoint. -/
theorem step_emit_nil
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .emit buffer [] [] output) =
      some
        (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    appendStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2FramedListAppend
