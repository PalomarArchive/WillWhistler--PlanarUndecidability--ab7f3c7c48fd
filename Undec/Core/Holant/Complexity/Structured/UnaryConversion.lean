module

public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# Converting an input-paid unary count to binary

The unary representation is a framed list of unit markers. Counting those
physical markers yields the same natural in its canonical binary encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- A standard two-tape program converts a unary natural word to binary. -/
noncomputable def unaryToBinary :
    Program ℕ ℕ unaryNatBitEncoding natBitEncoding :=
  (lengthFramedList unitBitEncoding).comp unaryMarkers

@[simp] theorem unaryToBinary_run (width : ℕ) :
    unaryToBinary.run width = width := by
  change (List.replicate width ()).length = width
  simp

end Undec.Core.Holant.Complexity.Structured
