module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.FramedListAppend

/-!
# Structured framed-list append

Proof-carrying registration of generic append for Undec.Core.Holant's self-delimiting
semantic-list encoding.  Element payloads remain opaque to the underlying
finite machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying append under any explicit element encoding. -/
noncomputable def appendFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (List α × List α)
      (List α)
      (TM2FramedListAppend.inputEncoding encoding)
      (TM2FramedListAppend.outputEncoding encoding) where
  run :=
    TM2FramedListAppend.appendValues
  outputSize :=
    TM2FramedListAppend.append_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedListAppend.append_polytime encoding

@[simp]
theorem appendFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (first second : List α) :
    (appendFramedList encoding).run
        (first, second) =
      first ++ second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
