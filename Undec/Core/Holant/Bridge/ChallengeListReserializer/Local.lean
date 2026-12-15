module

public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Definition

/-!
# Local transition equations for list reserialization

Each lemma corresponds to one public control phase of the finite machine.
The depth stack grows on a closing bracket in reverse traversal and shrinks
on an opening bracket. The final opening bracket of an entry transfers
control back to the outer-list scanner.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ListReserializer

open Undec.Core.Holant.Statement
open Turing

theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .initialise reset word [] [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_initialise (state : State)
    (input scratch : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step
      (cfg .initialise state input scratch depth output) =
      some (cfg .reverse state input scratch depth
        (true :: true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushFinish]
  rfl

theorem step_reverse_cons (state : State)
    (symbol : Alphabet) (remaining scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    machine.step
      (cfg .reverse state (symbol :: remaining)
        scratch depth output) =
      some (cfg .reverse (some symbol, false) remaining
        (symbol :: scratch) depth output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_reverse_nil (state : State)
    (scratch : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step (cfg .reverse state [] scratch depth output) =
      some (cfg .start reset [] scratch depth output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, reset]
  rfl

theorem step_start_ket (state : State)
    (remaining : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step
      (cfg .start state [] (.ket :: remaining) depth output) =
      some (cfg .between (some .ket, false) []
        remaining depth output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_between_bra (state : State)
    (output : List Bool) :
    machine.step (cfg .between state [] [.bra] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    cfg, reset]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_between_ket (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .between state [] (.ket :: remaining) [] output) =
      some (cfg .entry (some .ket, false) [] remaining [()]
        (symbolPayload .ket ++ [true, false] ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushSeparator,
    pushPayload, symbolPayload_eq_bits]
  rfl

theorem step_entry_atom (state : State)
    (symbol : Alphabet) (hbra : symbol ≠ .bra)
    (hket : symbol ≠ .ket)
    (remaining : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step
      (cfg .entry state [] (symbol :: remaining) depth output) =
      some (cfg .entry (some symbol, false) [] remaining depth
        (symbolPayload symbol ++ output)) := by
  cases symbol <;>
    simp_all [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, cfg, pushPayload,
      symbolPayload_eq_bits] <;>
    rfl

theorem step_entry_ket (state : State)
    (remaining : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step
      (cfg .entry state [] (.ket :: remaining) depth output) =
      some (cfg .entry (some .ket, false) [] remaining
        (() :: depth) (symbolPayload .ket ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushPayload,
    symbolPayload_eq_bits]
  rfl

theorem step_entry_bra_nested (state : State)
    (remaining : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    machine.step
      (cfg .entry state [] (.bra :: remaining)
        (() :: () :: depth) output) =
      some (cfg .entry (some .bra, true) [] remaining
        (() :: depth) (symbolPayload .bra ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushPayload,
    symbolPayload_eq_bits]
  rfl

theorem step_entry_bra_final (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .entry state [] (.bra :: remaining) [()] output) =
      some (cfg .afterEntry (some .bra, false) [] remaining []
        (symbolPayload .bra ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushPayload,
    symbolPayload_eq_bits]
  rfl

theorem step_afterEntry_comma (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .afterEntry state [] (.comma :: remaining) [] output) =
      some (cfg .between (some .comma, false) [] remaining [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

end Undec.Core.Holant.Bridge.ListReserializer
