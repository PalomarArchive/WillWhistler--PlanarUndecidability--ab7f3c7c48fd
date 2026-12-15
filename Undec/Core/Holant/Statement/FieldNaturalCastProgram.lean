module

public import Undec.Core.Holant.Statement.RationalScalarProgram
public import Undec.Core.Holant.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Binary natural numbers as fixed-field scalars

The multinomial program returns a binary natural. Its inclusion into a
fixed presented field is the composition of the natural-to-rational
normalizer and the already costed rational-scalar coordinate program.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Exact standard TM2 conversion from a binary natural to a fixed
presented-field scalar. -/
noncomputable def Presentation.naturalCastProgram
    {d : ℕ} (P : Presentation d) :
    Program ℕ P.K natBitEncoding P.bitEncoding :=
  (P.rationalScalarProgram.comp naturalToRational).transport
    (fun value => (value : P.K))
    (by intro value; simp)

@[simp] theorem Presentation.naturalCastProgram_run
    {d : ℕ} (P : Presentation d) (value : ℕ) :
    P.naturalCastProgram.run value = (value : P.K) := rfl

end Undec.Core.Holant.Statement
