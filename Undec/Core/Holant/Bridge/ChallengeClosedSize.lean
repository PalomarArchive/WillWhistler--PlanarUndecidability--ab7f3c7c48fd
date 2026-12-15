module

public import Undec.Core.Holant.Bridge.ChallengeClosedShape
public import Undec.Core.Holant.Diagram.CodeEncoding
public import Undec.Core.Holant.Statement.EncodingSize

/-!
# Structural size of the direct closed input shape

The exact shape-table count is linear in the statement's concrete input
encoding. This counts table entries, before binary widths and signature
payloads; a complete bit-size certificate needs a numeric code encoder.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- Every valid input's direct closed shape has at most five table items
per symbol of its statement encoding. -/
theorem closedShape_itemCount_le_five_inputLength
    {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hwell : code.WellFormed palette) :
    (closedShape code hwell.2.2.1 hwell.2.2.2).itemCount ≤
      5 * (encodeRawCode code).length := by
  rw [closedShape_itemCount]
  have hedge := edgeCount_le_encodeRawCode_length palette code hwell
  have hvertices := vertexRows_le_encodeRawCode_length code
  omega

/-- The same structural bound stated on the actual planar problem input
type, independent of the chosen coefficient presentation. -/
theorem closedShape_itemCount_le_five_planeInputLength
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (closedShape input.val input.property.1.2.2.1
        input.property.1.2.2.2).itemCount ≤
      5 * (encodePlaneInput P input).length := by
  rw [encodePlaneInput_length]
  exact closedShape_itemCount_le_five_inputLength
    P.palette input.val input.property.1

/-- The actual decodable bit encoding of the direct closed shape has a
cubic bound in the statement's concrete input length. -/
theorem closedShape_bitEncoding_size_le_inputLength_cubic
    {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hwell : code.WellFormed palette) :
    Diagram.ShapeCode.bitEncoding.size
        (closedShape code hwell.2.2.1 hwell.2.2.2) ≤
      1000 * (5 * (encodeRawCode code).length + 1) ^ 3 := by
  calc
    _ ≤ 1000 *
          ((closedShape code hwell.2.2.1 hwell.2.2.2).itemCount + 1) ^ 3 :=
      Diagram.ShapeCode.bitEncoding_size_le_cubic _
    _ ≤ _ := by
      gcongr
      exact closedShape_itemCount_le_five_inputLength palette code hwell

/-- The shape's bit-size bound on certified planar inputs. -/
theorem closedShape_bitEncoding_size_le_planeInputLength_cubic
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    Diagram.ShapeCode.bitEncoding.size
        (closedShape input.val input.property.1.2.2.1
          input.property.1.2.2.2) ≤
      1000 * (5 * (encodePlaneInput P input).length + 1) ^ 3 := by
  rw [encodePlaneInput_length]
  exact closedShape_bitEncoding_size_le_inputLength_cubic
    P.palette input.val input.property.1

end Undec.Core.Holant.Bridge
