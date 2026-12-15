module

public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Fixed families of structured programs

A construction-time fixed list of programs can print their outputs
as a physical framed list. This construction is generic in the
semantic input and output encodings and composes only standard-TM2
programs.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Assemble a fixed list of programs with the same input into one
framed-list output program. -/
noncomputable def listFixedPrograms
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output) :
    List (Program Input Output
      inputEncoding outputEncoding) →
      Program Input (List Output)
        inputEncoding (listBitEncoding outputEncoding)
  | [] =>
      constant inputEncoding
        (listBitEncoding outputEncoding) []
  | program :: programs =>
      (appendFramedList outputEncoding).comp
        (((singletonFramedList outputEncoding).comp
          program).fanout
            (listFixedPrograms inputEncoding
              outputEncoding programs))

@[simp] theorem listFixedPrograms_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (programs : List (Program Input Output
      inputEncoding outputEncoding))
    (input : Input) :
    (listFixedPrograms inputEncoding
      outputEncoding programs).run input =
        programs.map fun program => program.run input := by
  induction programs with
  | nil => rfl
  | cons program programs ih =>
      simp [listFixedPrograms, ih]

end Undec.Core.Holant.Complexity.Structured
