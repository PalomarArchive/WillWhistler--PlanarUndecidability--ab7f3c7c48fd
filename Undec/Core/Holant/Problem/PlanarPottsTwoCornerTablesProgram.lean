module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerFieldsProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt

/-!
# Physical two-corner writer retaining separate numeric rows

The public fields writer already computes the new dart count and the
concatenated rotation and pairing rows. Splitting that framed list at
the new count yields the two rows needed by a subsequent gadget step.
This composition remains a standard TM2 polynomial-time program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Sites Rows

/-- Framed standard TM2 for the two separate enlarged map tables. -/
noncomputable def twoCornerTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  (splitAtFramedList N).comp twoCornerFields

@[simp]
theorem twoCornerTables_run (first second : ℕ)
    (tables : List ℕ × List ℕ) :
    twoCornerTables.run ((first, second), tables) =
      twoCornerNumericTables first second tables := by
  rcases tables with ⟨rotation, pairing⟩
  change (splitAtFramedList N).run
      (twoCornerFields.run ((first, second), (rotation, pairing))) = _
  rw [twoCornerFields_run, splitAtFramedList_run]
  simp [twoCornerNumericFields, List.take_append,
    List.drop_append, twoCornerNumericTables]

end Undec.Core.Holant.Problem.Potts
