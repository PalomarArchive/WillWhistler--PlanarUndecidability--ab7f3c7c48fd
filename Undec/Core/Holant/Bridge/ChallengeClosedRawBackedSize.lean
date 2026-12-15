module

public import Undec.Core.Holant.Bridge.ChallengeClosedOutputSize
public import Undec.Core.Holant.Diagram.CodeLabelledRawBackedEncoding

/-!
# Raw-backed output size for the closed input diagram

The canonical closed labelled diagram has polynomial bit length under the
raw-backed shape representation used by the typed disjoint-union machine.
This is a size certificate for the executable constructor, not a running-time
certificate for constructing the diagram from the statement input.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity

/-- A decodable closed labelled-code representation whose shape bits are
the proof-free raw table bits. -/
def closedLabelledRawBackedBitEncoding :
    BitEncoding (Diagram.LabelledCode (fun _arity => Bool × ℕ)) :=
  Diagram.LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

/-- The closed constructor has polynomial output length even in the
raw-backed representation used by the concrete disjoint-union TM2. -/
theorem closedPlaneInput_polynomialOutputSize_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputBitEncoding P)
      closedLabelledRawBackedBitEncoding
      (closedLabelledPlaneInput P) := by
  have hchange : PolynomiallyBoundedBy
      (fun input : PlaneInput P =>
        closedLabelledRawBackedBitEncoding.size
          (closedLabelledPlaneInput P input))
      (fun input : PlaneInput P =>
        closedLabelledBitEncoding.size
          (closedLabelledPlaneInput P input)) := by
    refine ⟨2001, 3, ?_⟩
    intro input
    exact Diagram.LabelledCode.rawBacked_size_le_direct_cubic
      closedVertexLabelEncoding (closedLabelledPlaneInput P input)
  exact hchange.trans
    (closedPlaneInput_polynomialOutputSize_bitized P)

end Undec.Core.Holant.Bridge
