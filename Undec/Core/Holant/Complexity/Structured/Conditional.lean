module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.BooleanSelect

/-!
# Structured Boolean selection

Proof-carrying registration of the generic opaque Boolean selector. This is
the branch-join primitive for structured programs whose two candidate
outputs have already been computed.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Select the first candidate when the Boolean is true and the second
candidate when it is false. -/
noncomputable def selectByBool
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (Bool × (α × α)) α
      (prodBitEncoding boolBitEncoding
        (prodBitEncoding encoding encoding))
      encoding where
  run := TM2BooleanSelect.select
  outputSize :=
    TM2BooleanSelect.select_polynomialOutputSize
      encoding
  polytime :=
    TM2BooleanSelect.select_polytime encoding

@[simp]
theorem selectByBool_run
    {α : Type}
    (encoding : BitEncoding α)
    (condition : Bool)
    (whenTrue whenFalse : α) :
    (selectByBool encoding).run
        (condition, (whenTrue, whenFalse)) =
      if condition then whenTrue else whenFalse :=
  rfl

end Undec.Core.Holant.Complexity.Structured
