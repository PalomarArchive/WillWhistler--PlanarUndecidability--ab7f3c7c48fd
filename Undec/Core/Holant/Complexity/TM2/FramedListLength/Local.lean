module

public import Undec.Core.Holant.Complexity.TM2.FramedListLength.Definition

/-!
# Local transitions of framed-list length

These equations expose every transition used by the canonical exact run.
The framing scan consumes exactly one physical bit per transition.  The
counter phases touch only the binary output and private carry stacks.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListLength

open Turing

@[simp]
theorem lengthStacks_update_input
    (input replacement carry output : List Bool) :
    Function.update
        (lengthStacks input carry output)
        .input replacement =
      lengthStacks replacement carry output := by
  funext stack
  cases stack <;> simp [lengthStacks]

@[simp]
theorem lengthStacks_update_carry
    (input carry replacement output : List Bool) :
    Function.update
        (lengthStacks input carry output)
        .carry replacement =
      lengthStacks input replacement output := by
  funext stack
  cases stack <;> simp [lengthStacks]

@[simp]
theorem lengthStacks_update_output
    (input carry output replacement : List Bool) :
    Function.update
        (lengthStacks input carry output)
        .output replacement =
      lengthStacks input carry replacement := by
  funext stack
  cases stack <;> simp [lengthStacks]

/-- The standard initial configuration is the explicit token-scan
configuration with empty counter and carry stacks. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .token none word [] [] := by
  unfold Turing.initList cfg lengthStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- A leading zero starts one opaque payload token. -/
theorem step_token_payload
    (buffer : State)
    (bit : Bool)
    (remaining carry output : List Bool) :
    machine.step
        (cfg .token buffer
          (false :: bit :: remaining)
          carry output) =
      some
        (cfg .payload (some false)
          (bit :: remaining) carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- The payload bit is discarded without inspecting its value. -/
theorem step_payload
    (buffer : State)
    (bit : Bool)
    (remaining carry output : List Bool) :
    machine.step
        (cfg .payload buffer
          (bit :: remaining) carry output) =
      some
        (cfg .token (some bit)
          remaining carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- A leading one starts a separator-or-finish control token. -/
theorem step_token_control
    (buffer : State)
    (second : Bool)
    (remaining carry output : List Bool) :
    machine.step
        (cfg .token buffer
          (true :: second :: remaining)
          carry output) =
      some
        (cfg .control (some true)
          (second :: remaining) carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- A `10` separator starts one in-place binary increment. -/
theorem step_separator
    (buffer : State)
    (remaining carry output : List Bool) :
    machine.step
        (cfg .control buffer
          (false :: remaining) carry output) =
      some
        (cfg .increment (some false)
          remaining carry output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- The canonical `11` finish token halts with the current counter when
the physical input and private carry stacks are empty. -/
theorem step_finish
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .control buffer [true] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg, lengthStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Incrementing the empty high end creates a new active bit. -/
theorem step_increment_nil
    (buffer : State)
    (input carry : List Bool) :
    machine.step
        (cfg .increment buffer input carry []) =
      some
        (cfg .restore none input carry [true]) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- The first inactive counter bit becomes active and ends carry
propagation. -/
theorem step_increment_false
    (buffer : State)
    (input carry bits : List Bool) :
    machine.step
        (cfg .increment buffer input carry
          (false :: bits)) =
      some
        (cfg .restore (some false) input carry
          (true :: bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- An active low-order counter bit propagates carry and leaves one private
marker which will later become zero. -/
theorem step_increment_true
    (buffer : State)
    (input carry bits : List Bool) :
    machine.step
        (cfg .increment buffer input carry
          (true :: bits)) =
      some
        (cfg .increment (some true) input
          (true :: carry) bits) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- One carry marker restores one inactive low-order output bit. -/
theorem step_restore_cons
    (buffer : State)
    (marker : Bool)
    (input carry output : List Bool) :
    machine.step
        (cfg .restore buffer input
          (marker :: carry) output) =
      some
        (cfg .restore (some marker) input carry
          (false :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

/-- Empty carry scratch returns to physical token scanning and restores
the initial finite state. -/
theorem step_restore_nil
    (buffer : State)
    (input output : List Bool) :
    machine.step
        (cfg .restore buffer input [] output) =
      some
        (cfg .token none input [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, lengthStacks]
  rfl

end Undec.Core.Holant.Complexity.TM2FramedListLength
