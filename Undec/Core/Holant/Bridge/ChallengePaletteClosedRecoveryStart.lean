module

public import Undec.Core.Holant.Bridge.ChallengePalettePlanarInsertion
public import Undec.Core.Holant.Diagram.ClosedBipartitePorts

/-!
# Finite edge names for a closed planar palette code

The side tags on a locally consistent labelled code give a finite
left/right port matching. This is the first structural step toward turning
a constructed closed gadget back into the statement's `RawCode` instance
format. The numbering is an executable increasing order on left-side
ports; a reduction still needs a formal bit-time implementation proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Read the Boolean side tag of a labelled vertex. -/
def labelledVertexSide
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Fin code.shape.vertexCount → Bool :=
  fun vertex => (code.signatureCode vertex).1

/-- A certified closed palette code has a bijection between the two
families of ordered vertex ports. -/
def PalettePlaneCode.closedPortEquiv
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    code.shape.SidePort (labelledVertexSide code) false ≃
      code.shape.SidePort (labelledVertexSide code) true :=
  code.shape.bipartitePortEquiv hcode.wellFormed
    (labelledVertexSide code) hclosed hcode.colorConsistent.2

/-- The finite edge count of a closed labelled palette code. -/
def labelledBipartiteEdgeCount
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.bipartiteEdgeCount (labelledVertexSide code)

/-- Every edge consumes exactly two flags, and the recovered edge count
is bounded by the original numeric representation size. -/
theorem PalettePlaneCode.closed_edgeCounts
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    code.shape.flagCount =
        2 * labelledBipartiteEdgeCount code ∧
      labelledBipartiteEdgeCount code ≤ code.shape.flagCount := by
  constructor
  · exact code.shape.flagCount_eq_two_mul_bipartiteEdgeCount
      hcode.wellFormed (labelledVertexSide code)
      hclosed hcode.colorConsistent.2
  · exact code.shape.bipartiteEdgeCount_le_flagCount
      hcode.wellFormed (labelledVertexSide code)

end Undec.Core.Holant.Bridge
