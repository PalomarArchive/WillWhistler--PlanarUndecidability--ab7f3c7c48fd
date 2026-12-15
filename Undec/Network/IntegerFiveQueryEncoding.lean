module

public import Undec.Network.IntegerFiveQueryCode
public import Undec.Network.IntegerFiveQueryWriter
public import Undec.Statement.Encoding

/-! The literal query word for the physical signed Potts network. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant.Bridge Core.Holant.Problem

theorem cubicQueryNumeric_eq_toNumeric (label : ℕ) (input : PlanarPottsInput) :
    cubicQueryNumeric label input = (cubicQueryCode label input).toHolant.toNumeric := by
  simp [cubicQueryNumeric, cubicQueryCode, cubicQueryWireRow, Code.toHolant, Row.toHolant,
    Core.Holant.Statement.RawCode.toNumeric, Core.Holant.Statement.Row.toNumeric,
    List.map_map, Function.comp_def]

theorem cubicQueryWordProgram_correct (label : ℕ) (input : PlanarPottsInput) :
    (cubicQueryWordProgram label).run input = encodeCode (cubicQueryCode label input) := by
  rw [cubicQueryWordProgram_run, cubicQueryNumeric_eq_toNumeric,
    numericRawCodeStatementWord_toNumeric, encodeRawCode_toHolant]

/-- The padded source-table programs produce the exact official query encoding
in polynomial time on the original planar Potts input. -/
theorem cubicQueryCode_write_polytime (label : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput id
      (fun input => encodeCode (cubicQueryCode label input))) := by
  simpa only [cubicQueryNumeric_eq_toNumeric, numericRawCodeStatementWord_toNumeric,
    encodeRawCode_toHolant] using cubicQueryWord_write_polytime label

end Undec.IntegerFiveValues
