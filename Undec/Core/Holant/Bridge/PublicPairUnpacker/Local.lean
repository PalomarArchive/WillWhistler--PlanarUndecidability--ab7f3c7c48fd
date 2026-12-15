module

public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Definition

/-!
# Local transitions of the public pair unpacker
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.PublicPairUnpacker

open Undec.Core.Holant.Statement
open Turing

theorem step_start (state : State)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .start state (.bra :: remaining) first second output) =
    some (cfg .first (some .bra)
      remaining first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_first_cons (state : State)
    (symbol : Alphabet) (hcomma : symbol ≠ .comma)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .first state (symbol :: remaining) first second output) =
    some (cfg .first (some symbol)
      remaining (symbol :: first) second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, hcomma]
  rfl

theorem step_first_comma (state : State)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .first state (.comma :: remaining) first second output) =
    some (cfg .second (some .comma)
      remaining first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_second_cons (state : State)
    (symbol : Alphabet) (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .second state (symbol :: remaining) first second output) =
    some (cfg .second (some symbol)
      remaining first (symbol :: second) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_second_nil (state : State)
    (first second : List Alphabet) (output : List Bool) :
    machine.step (cfg .second state [] first second output) =
    some (cfg .skipOuterKet none [] first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_skip_outerKet (state : State)
    (remaining first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .skipOuterKet state [] first (.ket :: remaining) output) =
    some (cfg .emitSecond (some .ket)
      [] first remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_emitSecond_cons (state : State)
    (symbol : Alphabet) (remaining first : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .emitSecond state [] first (symbol :: remaining) output) =
    some (cfg .emitSecond (some symbol)
      [] first remaining
      (encodeAlphabetSymbol symbol ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

theorem step_emitSecond_nil (state : State)
    (first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .emitSecond state [] first [] output) =
    some (cfg .delimiter none [] first [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_delimiter (state : State)
    (first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .delimiter state [] first [] output) =
    some (cfg .emitFirst state [] first [] (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

theorem step_emitFirst_cons (state : State)
    (symbol : Alphabet) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .emitFirst state [] (symbol :: remaining) [] output) =
    some (cfg .emitFirst (some symbol)
      [] remaining []
      (productFirstPayload (encodeAlphabetSymbol symbol) ++
        output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, pushFramedCode,
    AlphabetMachine.symbolCode_eq_bits,
    productFirstPayload]
  rfl

theorem step_emitFirst_nil (state : State)
    (output : List Bool) :
    machine.step
      (cfg .emitFirst state [] [] [] output) =
    some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Bridge.PublicPairUnpacker
