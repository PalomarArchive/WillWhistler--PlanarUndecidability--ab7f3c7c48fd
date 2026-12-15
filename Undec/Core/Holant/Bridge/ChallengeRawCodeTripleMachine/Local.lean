module

public import Undec.Core.Holant.Bridge.ChallengeRawCodeTripleMachine.Definition

/-! Local transitions of the three-field raw-code serializer. -/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeTripleMachine

open Undec.Core.Holant.Statement
open Turing

theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .initialise none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_initialise (state : State)
    (input scratch output : List Bool) :
    machine.step (cfg .initialise state input scratch output) =
      some (cfg .first state input
        ((encodeAlphabetSymbol .bra).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

theorem step_first_payload (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .first state (false :: bit :: remaining) scratch output) =
      some (cfg .first (some bit) remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_first_delimiter (state : State)
    (remaining scratch output : List Bool) :
    machine.step
      (cfg .first state (true :: remaining) scratch output) =
      some (cfg .second (some true) remaining
        ((encodeAlphabetSymbol .comma).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

theorem step_second_payload (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .second state (false :: bit :: remaining) scratch output) =
      some (cfg .second (some bit) remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_second_delimiter (state : State)
    (remaining scratch output : List Bool) :
    machine.step
      (cfg .second state (true :: remaining) scratch output) =
      some (cfg .third (some true) remaining
        ((encodeAlphabetSymbol .comma).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

theorem step_third_cons (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step (cfg .third state (bit :: remaining) scratch output) =
      some (cfg .third (some bit) remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_third_nil (state : State)
    (scratch output : List Bool) :
    machine.step (cfg .third state [] scratch output) =
      some (cfg .emit none []
        ((encodeAlphabetSymbol .ket).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

theorem step_emit_cons (state : State)
    (bit : Bool) (remaining output : List Bool) :
    machine.step (cfg .emit state [] (bit :: remaining) output) =
      some (cfg .emit (some bit) [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emit_nil (state : State)
    (output : List Bool) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Bridge.RawCodeTripleMachine
