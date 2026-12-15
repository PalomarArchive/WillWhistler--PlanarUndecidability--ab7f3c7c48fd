module

public import Undec.Core.Holant.Problem.CountingTM2DeterministicTableau

/-!
# Input injectivity from a deterministic decoding machine

If one deterministic TM2 reads an input word and outputs an injective
encoding of that input's semantic value, equal input words must encode
equal values. This gives a reusable way to prove injectivity of nested
public grammars after a checked physical parser has been constructed.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity

/-- A deterministic polynomial-time identity transducer into an
injective output encoding certifies that its input encoding is
injective. Only determinism and exact output are used. -/
theorem input_injective_of_tm2_identity
    {α αΓ βΓ : Type}
    {input : α → List αΓ} {output : α → List βΓ}
    (machine : Turing.TM2ComputableInPolyTime input output id)
    (houtput : Function.Injective output) :
    Function.Injective input := by
  intro first second hinput
  have hfirst :=
    Undec.Core.Holant.Problem.TM2DeterministicTableau.tm2_final_row
      (tm := machine.tm)
      (List.map machine.inputAlphabet.invFun (input first))
      (List.map machine.outputAlphabet.invFun (output first))
      (machine.time.eval (input first).length)
      (machine.outputsFun first)
  have hsecond :=
    Undec.Core.Holant.Problem.TM2DeterministicTableau.tm2_final_row
      (tm := machine.tm)
      (List.map machine.inputAlphabet.invFun (input second))
      (List.map machine.outputAlphabet.invFun (output second))
      (machine.time.eval (input second).length)
      (machine.outputsFun second)
  rw [hinput] at hfirst
  have hencoded :
      List.map machine.outputAlphabet.invFun (output first) =
        List.map machine.outputAlphabet.invFun (output second) :=
    Undec.Core.Holant.Problem.TM2DeterministicTableau.haltList_injective
      machine.tm (hfirst.symm.trans hsecond)
  have hwords := congrArg
    (List.map machine.outputAlphabet.toFun) hencoded
  have hplain : output first = output second := by
    simpa [List.map_map, Function.comp_def] using hwords
  exact houtput hplain

end Undec.Core.Holant.Complexity
