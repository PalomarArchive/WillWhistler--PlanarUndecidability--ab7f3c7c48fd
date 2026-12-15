module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List

/-!
# Exact linear-time reversal of self-delimiting lists

This module reverses an arbitrary semantic list under Undec.Core.Holant's canonical
self-delimiting list encoding.  Element payloads are never decoded or
interpreted.  The machine recognises only the public two-bit framing:

* `0b` is a payload token;
* `10` terminates one element;
* `11` terminates the list.

For each element, the machine first reverses its complete encoded frame onto
a private stack and then reverses that frame onto the output.  Successive
frames are therefore prepended in reverse element order while every opaque
payload retains its original bit order.  A fixed `11` terminator is placed on
the output before the scan begins.

The exact recursive run, a linear bound `3n + 1`, exact output size, and the
standard `PolytimeComputable` endpoint are all explicit.  No structured
program, diagram, source, algebra, or dichotomy module is imported.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedList

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Input, current-element scratch, and final output stacks. -/
inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by
    cases stack <;> simp

/-- Control phases of the framed-list reversal machine. -/
inductive Label
  | initialise
  | token
  | payload
  | control
  | transfer
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.initialise, .token, .payload,
      .control, .transfer}
  complete label := by
    cases label <;> simp

/-- The finite state buffers the bit most recently popped. -/
abbrev State :=
  Option Bool

/-- Reverse the order of framed list elements while treating every element
payload as an opaque bitstring. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .initialise
  σ := State
  initialState := none
  m
    | .initialise =>
        .push .output (fun _ => true)
          (.push .output (fun _ => true)
            (.goto fun _ => .token))
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .control)
              (.push .scratch (fun _ => false)
                (.goto fun _ => .payload)))
            (.load (fun _ => none) .halt))
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .scratch
              (fun state => state.getD false)
              (.goto fun _ => .token))
            (.load (fun _ => none) .halt))
    | .control =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.load (fun _ => none) .halt)
              (.push .scratch (fun _ => true)
                (.push .scratch (fun _ => false)
                  (.goto fun _ => .transfer))))
            (.load (fun _ => none) .halt))
    | .transfer =>
        .pop .scratch (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .transfer))
            (.goto fun _ => .token))

/-- Complete three-stack invariant. -/
def framedStacks
    (input scratch output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

@[simp]
theorem framedStacks_input
    (input scratch output : List Bool) :
    framedStacks input scratch output .input = input :=
  rfl

@[simp]
theorem framedStacks_scratch
    (input scratch output : List Bool) :
    framedStacks input scratch output .scratch = scratch :=
  rfl

@[simp]
theorem framedStacks_output
    (input scratch output : List Bool) :
    framedStacks input scratch output .output = output :=
  rfl

@[simp]
theorem framedStacks_update_input
    (input replacement scratch output :
      List Bool) :
    Function.update
        (framedStacks input scratch output)
        .input replacement =
      framedStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [framedStacks]

@[simp]
theorem framedStacks_update_scratch
    (input scratch replacement output :
      List Bool) :
    Function.update
        (framedStacks input scratch output)
        .scratch replacement =
      framedStacks input replacement output := by
  funext stack
  cases stack <;> simp [framedStacks]

@[simp]
theorem framedStacks_update_output
    (input scratch output replacement :
      List Bool) :
    Function.update
        (framedStacks input scratch output)
        .output replacement =
      framedStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [framedStacks]

/-- A machine configuration exposing every audit-relevant component. -/
def cfg
    (label : Label)
    (buffer : State)
    (input scratch output : List Bool) :
    machine.Cfg where
  l := some label
  var := buffer
  stk := framedStacks input scratch output

/-- The standard initial configuration uses the initialisation label and
empty work stacks. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .initialise none word [] [] := by
  unfold Turing.initList cfg framedStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local transition equations -/

/-- Initialisation writes the fixed final `11` token before any element
frame is processed. -/
theorem step_initialise
    (input : List Bool) :
    machine.step
        (cfg .initialise none input [] []) =
      some
        (cfg .token none input []
          [true, true]) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- A payload token's leading zero is copied to the element scratch stack. -/
theorem step_token_payload
    (buffer : State)
    (bit : Bool)
    (remaining scratch output : List Bool) :
    machine.step
        (cfg .token buffer
          (false :: bit :: remaining)
          scratch output) =
      some
        (cfg .payload (some false)
          (bit :: remaining)
          (false :: scratch) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- The second bit of a payload token is copied to element scratch. -/
theorem step_payload
    (buffer : State)
    (bit : Bool)
    (remaining scratch output : List Bool) :
    machine.step
        (cfg .payload buffer
          (bit :: remaining) scratch output) =
      some
        (cfg .token (some bit)
          remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- A control token's leading one is buffered in finite control. -/
theorem step_token_control
    (buffer : State)
    (second : Bool)
    (remaining scratch output : List Bool) :
    machine.step
        (cfg .token buffer
          (true :: second :: remaining)
          scratch output) =
      some
        (cfg .control (some true)
          (second :: remaining)
          scratch output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- A `10` separator completes the reversed element frame and starts its
transfer to output. -/
theorem step_separator
    (buffer : State)
    (remaining scratch output : List Bool) :
    machine.step
        (cfg .control buffer
          (false :: remaining) scratch output) =
      some
        (cfg .transfer (some false)
          remaining
          (false :: true :: scratch) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- On a canonical run, the `11` finish token is encountered with empty
input and scratch stacks and halts with the accumulated output. -/
theorem step_finish
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .control buffer [true] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg, framedStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- One transfer step moves one reversed-frame bit to output. -/
theorem step_transfer_cons
    (buffer : State)
    (bit : Bool)
    (remaining input output : List Bool) :
    machine.step
        (cfg .transfer buffer input
          (bit :: remaining) output) =
      some
        (cfg .transfer (some bit) input
          remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-- An empty scratch stack returns control to token scanning. -/
theorem step_transfer_nil
    (buffer : State)
    (input output : List Bool) :
    machine.step
        (cfg .transfer buffer input [] output) =
      some
        (cfg .token none input [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, framedStacks]
  rfl

/-! ## Exact recursive runs -/

/-- Raw frame corresponding to one opaque payload word. -/
def payloadFrame (payload : List Bool) :
    List Bool :=
  framedListPayload payload ++ [true, false]

@[simp]
theorem payloadFrame_length
    (payload : List Bool) :
    (payloadFrame payload).length =
      2 * (payload.length + 1) := by
  simp [payloadFrame, Nat.mul_add]

/-- Scanning one payload and its separator places the reversed complete
frame above any pre-existing scratch suffix. -/
def scanFrame_evalsInTime
    (buffer : State)
    (payload remaining scratch output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        (payloadFrame payload ++ remaining)
        scratch output)
      (some
        (cfg .transfer (some false)
          remaining
          ((payloadFrame payload).reverse ++
            scratch)
          output))
      (payloadFrame payload).length := by
  induction payload generalizing buffer scratch with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .token buffer
              (payloadFrame [] ++ remaining)
              scratch output)
            (some
              (cfg .control (some true)
                (false :: remaining)
                scratch output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [payloadFrame] using
              (step_token_control buffer false
                remaining scratch output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .control (some true)
              (false :: remaining)
              scratch output)
            (some
              (cfg .transfer (some false)
                remaining
                (false :: true :: scratch)
                output))
            1 :=
        evalsToInTime_one machine.step
          (step_separator (some true)
            remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .token buffer
            (payloadFrame [] ++ remaining)
            scratch output)
          (cfg .control (some true)
            (false :: remaining)
            scratch output)
          (some
            (cfg .transfer (some false)
              remaining
              (false :: true :: scratch)
              output))
          firstStep secondStep
      simpa [payloadFrame] using complete
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .token buffer
              (payloadFrame (bit :: payload) ++
                remaining)
              scratch output)
            (some
              (cfg .payload (some false)
                (bit ::
                  (payloadFrame payload ++
                    remaining))
                (false :: scratch) output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [payloadFrame,
                List.append_assoc] using
              (step_token_payload buffer bit
                (payloadFrame payload ++ remaining)
                scratch output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .payload (some false)
              (bit ::
                (payloadFrame payload ++
                  remaining))
              (false :: scratch) output)
            (some
              (cfg .token (some bit)
                (payloadFrame payload ++ remaining)
                (bit :: false :: scratch)
                output))
            1 :=
        evalsToInTime_one machine.step
          (step_payload (some false) bit
            (payloadFrame payload ++ remaining)
            (false :: scratch) output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .token buffer
            (payloadFrame (bit :: payload) ++
              remaining)
            scratch output)
          (cfg .payload (some false)
            (bit ::
              (payloadFrame payload ++ remaining))
            (false :: scratch) output)
          (some
            (cfg .token (some bit)
              (payloadFrame payload ++ remaining)
              (bit :: false :: scratch)
              output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (payloadFrame payload).length
          (cfg .token buffer
            (payloadFrame (bit :: payload) ++
              remaining)
            scratch output)
          (cfg .token (some bit)
            (payloadFrame payload ++ remaining)
            (bit :: false :: scratch)
            output)
          (some
            (cfg .transfer (some false)
              remaining
              ((payloadFrame payload).reverse ++
                (bit :: false :: scratch))
              output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: false :: scratch))
      convert complete using 1 <;>
        simp [payloadFrame, List.reverse_cons,
          List.append_assoc]

/-- Transfer reverses the scratch stack onto output and costs one step per
stored bit plus one empty-stack transition. -/
def transfer_evalsInTime
    (buffer : State)
    (input stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .transfer buffer input stored output)
      (some
        (cfg .token none input []
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_transfer_nil buffer input output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .transfer buffer input
              (bit :: stored) output)
            (some
              (cfg .transfer (some bit) input
                stored (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_transfer_cons buffer bit
            stored input output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .transfer buffer input
            (bit :: stored) output)
          (cfg .transfer (some bit) input
            stored (bit :: output))
          (some
            (cfg .token none input []
              (stored.reverse ++
                (bit :: output))))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- A complete element frame is prepended to output without changing its
internal bit order. -/
def frame_evalsInTime
    (buffer : State)
    (payload remaining output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        (payloadFrame payload ++ remaining)
        [] output)
      (some
        (cfg .token none remaining []
          (payloadFrame payload ++ output)))
      (2 * (payloadFrame payload).length + 1) := by
  have scan :=
    scanFrame_evalsInTime buffer payload
      remaining [] output
  have transfer :=
    transfer_evalsInTime (some false)
      remaining (payloadFrame payload).reverse
      output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (payloadFrame payload).length
      ((payloadFrame payload).reverse.length + 1)
      (cfg .token buffer
        (payloadFrame payload ++ remaining)
        [] output)
      (cfg .transfer (some false)
        remaining (payloadFrame payload).reverse
        output)
      (some
        (cfg .token none remaining []
          ((payloadFrame payload).reverse.reverse ++
            output)))
      (by simpa using scan)
      transfer
  convert complete using 1 <;> simp
  omega

/-- The final `11` token halts in exactly two transitions. -/
def finish_evalsInTime
    (buffer : State)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer [true, true] [] output)
      (some (Turing.haltList machine output))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .token buffer [true, true] [] output)
        (some
          (cfg .control (some true)
            [true] [] output))
        1 :=
    evalsToInTime_one machine.step
      (step_token_control buffer true [] [] output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .control (some true)
          [true] [] output)
        (some (Turing.haltList machine output))
        1 :=
    evalsToInTime_one machine.step
      (step_finish (some true) output)
  simpa using
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .token buffer [true, true] [] output)
      (cfg .control (some true) [true] [] output)
      (some (Turing.haltList machine output))
      firstStep secondStep

/-- Exact recursive cost of scanning all element frames and the final token,
excluding the one initialisation transition. -/
def listScanTime {α : Type}
    (encoding : BitEncoding α) :
    List α → ℕ
  | [] => 2
  | value :: values =>
      2 * (framedListElement
        encoding value).length + 1 +
        listScanTime encoding values

/-- Scanning a canonical encoded list prepends its frames in reverse element
order above any pre-existing output suffix. -/
def list_evalsInTime {α : Type}
    (encoding : BitEncoding α)
    (values : List α)
    (buffer : State)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        ((listBitEncoding encoding).encode values)
        [] output)
      (some
        (Turing.haltList machine
          (framedListBody encoding values.reverse ++
            output)))
      (listScanTime encoding values) := by
  induction values generalizing buffer output with
  | nil =>
      simpa [listScanTime,
        listBitEncoding_encode_nil] using
        finish_evalsInTime buffer output
  | cons value values induction =>
      have frame :
          framedListElement encoding value =
            payloadFrame
              (encoding.encode value) :=
        rfl
      have firstRun :=
        frame_evalsInTime buffer
          (encoding.encode value)
          ((listBitEncoding encoding).encode
            values)
          output
      rw [← frame] at firstRun
      have tailRun :=
        induction none
          (framedListElement encoding value ++
            output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (2 *
              (framedListElement
                encoding value).length + 1)
          (listScanTime encoding values)
          (cfg .token buffer
            ((listBitEncoding encoding).encode
              (value :: values))
            [] output)
          (cfg .token none
            ((listBitEncoding encoding).encode
              values)
            []
            (framedListElement encoding value ++
              output))
          (some
            (Turing.haltList machine
              (framedListBody encoding
                  values.reverse ++
                framedListElement encoding value ++
                  output)))
          (by
            simpa only
              [listBitEncoding_encode_cons] using
                firstRun)
          (by simpa [List.append_assoc] using
            tailRun)
      simpa [listScanTime, List.reverse_cons,
        List.append_assoc, Nat.add_comm,
        Nat.add_left_comm] using complete

/-- Complete canonical run, including initialisation. -/
def reverse_evalsInTime {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((listBitEncoding encoding).encode values))
      (some
        (Turing.haltList machine
          ((listBitEncoding encoding).encode
            values.reverse)))
      (listScanTime encoding values + 1) := by
  rw [initList_eq_cfg]
  have initialStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .initialise none
          ((listBitEncoding encoding).encode values)
          [] [])
        (some
          (cfg .token none
            ((listBitEncoding encoding).encode values)
            [] [true, true]))
        1 :=
    evalsToInTime_one machine.step
      (step_initialise
        ((listBitEncoding encoding).encode values))
  have listRun :=
    list_evalsInTime encoding values none
      [true, true]
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1
      (listScanTime encoding values)
      (cfg .initialise none
        ((listBitEncoding encoding).encode values)
        [] [])
      (cfg .token none
        ((listBitEncoding encoding).encode values)
        [] [true, true])
      (some
        (Turing.haltList machine
          (framedListBody encoding values.reverse ++
            [true, true])))
      initialStep listRun
  simpa only
    [listBitEncoding_encode_eq_body] using
      complete

/-! ## Linear bound and standard endpoint -/

/-- The recursive scan cost is at most three times the canonical input
length. -/
theorem listScanTime_le {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    listScanTime encoding values ≤
      3 * (listBitEncoding encoding).size values := by
  induction values with
  | nil =>
      simp [listScanTime, BitEncoding.size,
        listBitEncoding_encode_nil]
  | cons value values induction =>
      have hframe :
          2 ≤
            (framedListElement
              encoding value).length := by
        simp [framedListElement_length]
      simp only [listScanTime,
        BitEncoding.size,
        listBitEncoding_encode_cons,
        List.length_append]
      change
        2 *
              (framedListElement
                encoding value).length +
            1 +
              listScanTime encoding values ≤
          3 *
            ((framedListElement
                encoding value).length +
              (listBitEncoding encoding).size
                values)
      omega

/-- The complete run fits the explicit polynomial `3X + 1`. -/
theorem reverse_time_le {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    listScanTime encoding values + 1 ≤
      3 * (listBitEncoding encoding).size values +
        1 := by
  have hscan :=
    listScanTime_le encoding values
  omega

/-- Explicit standard-machine witness for framed semantic list reversal. -/
noncomputable def reversePolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (listBitEncoding encoding).encode
      (listBitEncoding encoding).encode
      List.reverse where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 1
  outputsFun values := by
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((listBitEncoding encoding).encode
              values).length
            (3 * Polynomial.X + 1))
        (reverse_evalsInTime encoding values)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            reverse_time_le encoding values)
    convert run using 1 <;> simp

/-- Semantic list reversal preserves exact framed representation size. -/
@[simp]
theorem reverse_size {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    (listBitEncoding encoding).size values.reverse =
      (listBitEncoding encoding).size values :=
  listBitEncoding_size_reverse encoding values

/-- Semantic list reversal has polynomial output size under every element
encoding. -/
theorem reverse_polynomialOutputSize
    {α : Type}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (listBitEncoding encoding)
      (listBitEncoding encoding)
      List.reverse := by
  refine ⟨1, 1, ?_⟩
  intro values
  change
    (listBitEncoding encoding).size values.reverse ≤
      1 *
        ((listBitEncoding encoding).size values + 1) ^
          1
  rw [listBitEncoding_size_reverse]
  simp

/-- Reversal of an arbitrary self-delimiting list reaches Undec.Core.Holant's standard
polynomial-time endpoint without inspecting element payloads. -/
theorem reverse_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (listBitEncoding encoding)
      (listBitEncoding encoding)
      List.reverse :=
  ⟨reversePolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2FramedList
