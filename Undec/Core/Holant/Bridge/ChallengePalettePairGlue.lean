module

public import Undec.Core.Holant.Bridge.ChallengePaletteBipartite
public import Undec.Core.Holant.Diagram.CodeGlueBipartite

/-!
# Colour-safe pair gluing of palette-labelled codes

The numeric pair-gluing operation retains every vertex and its arity.
For side-tag and palette-index labels, it therefore retains the complete
label table literally. This module states the colour conditions needed
to turn two exposed legs into a valid bipartite internal edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- An explicit colour for the vertex reached by every exposed boundary
wire. This excludes boundary-to-boundary strands and supplies the data
needed to certify each pair of an interface fold. -/
def BoundaryColoured
    (code : LabelledCode (fun _ => Bool × ℕ))
    (boundaryColour : Fin code.shape.boundaryCount → Bool) : Prop :=
  ∀ boundary,
    code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1)
      boundary (boundaryColour boundary)

theorem paletteCorolla_boundaryColoured
    {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    BoundaryColoured (paletteCorolla palette side index)
      (fun _ => side) :=
  paletteCorolla_boundaryMeetsSide palette side index

/-- Glue two boundary labels of one palette-labelled code, retaining
its vertex labels and their order. -/
def gluePairPalette
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second) :
    LabelledCode (fun _ => Bool × ℕ) where
  shape := code.shape.gluePair hwell first second hdistinct
  signatureCode := code.signatureCode

theorem gluePairPalette_wellFormed
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second) :
    (gluePairPalette code hwell first second hdistinct).shape.WellFormed :=
  code.shape.gluePair_wellFormed hwell first second hdistinct

theorem gluePairPalette_supported
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (hsupported : PaletteSupported palette code) :
    PaletteSupported palette
      (gluePairPalette code hwell first second hdistinct) := by
  intro vertex
  change Fin code.shape.vertexCount at vertex
  change PaletteLabelValid palette
    ((code.shape.gluePair hwell first second hdistinct).arity vertex)
    (code.signatureCode vertex)
  rw [ShapeCode.gluePair_arity]
  exact hsupported vertex

theorem gluePairPalette_bipartiteEdges
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (firstSide secondSide : Bool)
    (hcolour : BipartiteEdges code)
    (hfirst : code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1) first firstSide)
    (hsecond : code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1) second secondSide)
    (hopposite : firstSide ≠ secondSide) :
    BipartiteEdges
      (gluePairPalette code hwell first second hdistinct) := by
  change (code.shape.gluePair hwell first second hdistinct).IsBipartite
    (fun vertex => (code.signatureCode vertex).1)
  exact code.shape.gluePair_isBipartite hwell
    (fun vertex => (code.signatureCode vertex).1)
    hcolour first second hdistinct firstSide secondSide
    hfirst hsecond hopposite

/-- Pair gluing preserves the combined local palette and edge condition
when its two exposed legs have opposite vertex colours. -/
theorem gluePairPalette_colorConsistent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (firstSide secondSide : Bool)
    (hconsistent : PaletteColorConsistent palette code)
    (hfirst : code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1) first firstSide)
    (hsecond : code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1) second secondSide)
    (hopposite : firstSide ≠ secondSide) :
    PaletteColorConsistent palette
      (gluePairPalette code hwell first second hdistinct) :=
  ⟨gluePairPalette_supported palette code hwell first second
      hdistinct hconsistent.1,
    gluePairPalette_bipartiteEdges code hwell first second hdistinct
      firstSide secondSide hconsistent.2 hfirst hsecond hopposite⟩

/-- The boundary-colour table inherited after deleting two positions. -/
def survivingBoundaryColour
    (code : LabelledCode (fun _ => Bool × ℕ))
    (boundaryColour : Fin code.shape.boundaryCount → Bool)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second) :
    Fin (code.shape.boundaryCount - 2) → Bool :=
  fun boundary => boundaryColour
    ((Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm boundary).val

/-- Every unglued boundary leg retains its assigned far-end colour. -/
theorem gluePairPalette_boundaryColoured
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (boundaryColour : Fin code.shape.boundaryCount → Bool)
    (hboundary : BoundaryColoured code boundaryColour) :
    BoundaryColoured
      (gluePairPalette code hwell first second hdistinct)
      (survivingBoundaryColour code boundaryColour
        first second hdistinct) := by
  intro boundary
  change Fin (code.shape.boundaryCount - 2) at boundary
  change (code.shape.gluePair hwell first second hdistinct).BoundaryEndColour
    (fun vertex => (code.signatureCode vertex).1)
    boundary
    (survivingBoundaryColour code boundaryColour
      first second hdistinct boundary)
  exact code.shape.gluePair_boundaryEndColour_surviving hwell
    (fun vertex => (code.signatureCode vertex).1)
    first second hdistinct (boundaryColour first)
    (boundaryColour
      ((Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm boundary).val)
    (hboundary first) boundary
    (hboundary _)

/-- A complete finite certificate for one colour-safe boundary pair
glue: internal edges remain bipartite and all other boundary colours are
retained for later folds. -/
theorem gluePairPalette_colourCertificate
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (boundaryColour : Fin code.shape.boundaryCount → Bool)
    (hconsistent : PaletteColorConsistent palette code)
    (hboundary : BoundaryColoured code boundaryColour)
    (hopposite : boundaryColour first ≠ boundaryColour second) :
    PaletteColorConsistent palette
        (gluePairPalette code hwell first second hdistinct) ∧
      BoundaryColoured
        (gluePairPalette code hwell first second hdistinct)
        (survivingBoundaryColour code boundaryColour
          first second hdistinct) := by
  constructor
  · exact gluePairPalette_colorConsistent palette code hwell
      first second hdistinct
      (boundaryColour first) (boundaryColour second)
      hconsistent (hboundary first) (hboundary second) hopposite
  · exact gluePairPalette_boundaryColoured code hwell
      first second hdistinct boundaryColour hboundary

end Undec.Core.Holant.Bridge
