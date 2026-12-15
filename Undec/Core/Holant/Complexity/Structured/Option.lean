module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.OptionDefault

/-!
# Structured option primitives

Registration of encoded option defaulting at the proof-carrying structured
program interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Return a present encoded value, or one fixed default value when absent. -/
noncomputable def optionGetD
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    Program (Option α) α
      (optionBitEncoding encoding)
      encoding where
  run := TM2OptionDefault.getD default
  outputSize :=
    TM2OptionDefault.getD_polynomialOutputSize
      encoding default
  polytime :=
    TM2OptionDefault.getD_polytime
      encoding default

@[simp]
theorem optionGetD_run
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (value : Option α) :
    (optionGetD encoding default).run value =
      value.getD default :=
  rfl

end Undec.Core.Holant.Complexity.Structured
