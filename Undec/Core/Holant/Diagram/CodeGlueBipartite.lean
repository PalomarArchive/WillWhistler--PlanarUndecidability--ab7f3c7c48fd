module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Diagram.GlueBipartite

/-!
# Two-colour pair gluing on numeric shape codes

The colour argument is independent of any signature palette. A structural
diagram supplies the semantic pair-gluing lemma; the canonical finite
presentation transports it back to numeric flags and vertex positions.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.HalfEdge

universe u

/-- All numeric edges between vertex ports join opposite colours. -/
def IsBipartite (code : ShapeCode)
    (colour : Fin code.vertexCount → Bool) : Prop :=
  ∀ (first : Fin code.vertexCount)
    (firstPort : Fin (code.arity first))
    (second : Fin code.vertexCount)
    (secondPort : Fin (code.arity second)),
    code.pairing (code.portFlag first firstPort) =
      code.portFlag second secondPort →
      colour first ≠ colour second

/-- The far end of a numeric boundary flag reaches a vertex of one
specified colour. -/
def BoundaryEndColour (code : ShapeCode)
    (colour : Fin code.vertexCount → Bool)
    (boundary : Fin code.boundaryCount) (side : Bool) : Prop :=
  ∃ (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)),
    code.pairing (code.boundaryFlag boundary) =
      code.portFlag vertex port ∧
      colour vertex = side

/-- The structural diagram reads exactly the numeric colour condition. -/
theorem isBipartite_iff_structuralDiagram
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool) :
    code.IsBipartite colour ↔
      (code.structuralDiagram hwell).Bipartite colour := by
  rfl

/-- The numeric and structural boundary-end conditions coincide. -/
theorem boundaryEndColour_iff_structuralDiagram
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (boundary : Fin code.boundaryCount) (side : Bool) :
    code.BoundaryEndColour colour boundary side ↔
      (code.structuralDiagram hwell).BoundaryEndColour
        colour boundary side := by
  rfl

/-- Transport a two-colour semantic diagram through its explicit finite
flag and vertex numberings. -/
theorem ofHalfEdge_isBipartite
    {R : Type u} {domainCardinality : ℕ}
    {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (hcolour : diagram.Bipartite colour)
    {flagCount vertexCount boundaryCount : ℕ}
    (flagEquiv : diagram.Flag ≃ Fin flagCount)
    (vertexEquiv : diagram.Vertex ≃ Fin vertexCount)
    (boundaryEquiv : Boundary ≃ Fin boundaryCount) :
    (ofHalfEdge diagram flagEquiv vertexEquiv boundaryEquiv).IsBipartite
      (fun vertex => colour (vertexEquiv.symm vertex)) := by
  intro first firstPort second secondPort hpair
  have hsource : diagram.pairing
      (diagram.portFlag (vertexEquiv.symm first) firstPort) =
      diagram.portFlag (vertexEquiv.symm second) secondPort := by
    apply flagEquiv.injective
    simpa only [ofHalfEdge, Equiv.symm_apply_apply] using hpair
  exact hcolour (vertexEquiv.symm first) firstPort
    (vertexEquiv.symm second) secondPort hsource

/-- Gluing two numeric boundary legs whose far ends have opposite
colours preserves every internal edge colour. The boundary-end hypotheses
force the open rewiring branch. -/
theorem gluePair_isBipartite
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hcolour : code.IsBipartite colour)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (firstSide secondSide : Bool)
    (hfirst : code.BoundaryEndColour colour first firstSide)
    (hsecond : code.BoundaryEndColour colour second secondSide)
    (hopposite : firstSide ≠ secondSide) :
    (code.gluePair hwell first second hdistinct).IsBipartite
      colour := by
  let diagram := code.structuralDiagram hwell
  have hopen : code.pairing (code.boundaryFlag first) ≠
      code.boundaryFlag second := by
    exact (boundaryEndColour_iff_structuralDiagram
      code hwell colour first firstSide).mp hfirst
      |>.not_pairing_boundaryFlag diagram colour first second firstSide
  have hsemantic :
      (diagram.gluePairOpen first second hdistinct hopen).Bipartite
        colour := by
    apply Bipartite.gluePairOpen diagram colour
      ((isBipartite_iff_structuralDiagram code hwell colour).mp hcolour)
      first second hdistinct firstSide secondSide
      ((boundaryEndColour_iff_structuralDiagram
        code hwell colour first firstSide).mp hfirst)
      ((boundaryEndColour_iff_structuralDiagram
        code hwell colour second secondSide).mp hsecond)
      hopposite
  have hpresentation := ofHalfEdge_isBipartite
    (diagram.gluePairOpen first second hdistinct hopen)
    colour hsemantic
    (code.survivingFlagEquiv hwell first second hdistinct)
    (Equiv.refl (Fin code.vertexCount))
    (Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct)
  simpa [gluePair, hopen, IsBipartite, diagram,
    structuralDiagram, ShapeCode.denote, ofHalfEdge]
    using hpresentation

/-- An unselected numeric boundary position keeps its vertex far end
when two other boundary positions are glued. -/
theorem gluePair_boundaryEndColour_surviving
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (firstSide side : Bool)
    (hfirst : code.BoundaryEndColour colour first firstSide)
    (boundary : Fin (code.boundaryCount - 2))
    (hold : code.BoundaryEndColour colour
      ((Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm boundary).val side) :
    (code.gluePair hwell first second hdistinct).BoundaryEndColour
      colour boundary side := by
  let diagram := code.structuralDiagram hwell
  let boundaryEquiv :=
    Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct
  let old := boundaryEquiv.symm boundary
  have hopen : code.pairing (code.boundaryFlag first) ≠
      code.boundaryFlag second := by
    exact (boundaryEndColour_iff_structuralDiagram
      code hwell colour first firstSide).mp hfirst
      |>.not_pairing_boundaryFlag diagram colour first second firstSide
  have hsemantic :
      (diagram.gluePairOpen first second hdistinct hopen).BoundaryEndColour
        colour old side := by
    exact BoundaryEndColour.gluePairOpen_surviving
      diagram colour first second hdistinct hopen old side
      ((boundaryEndColour_iff_structuralDiagram
        code hwell colour old.val side).mp hold)
  rcases hsemantic with ⟨vertex, port, hpair, hside⟩
  have hpresentation :
      (ofHalfEdge
        (diagram.gluePairOpen first second hdistinct hopen)
        (code.survivingFlagEquiv hwell first second hdistinct)
        (Equiv.refl (Fin code.vertexCount))
        boundaryEquiv).BoundaryEndColour colour boundary side := by
    refine ⟨vertex, port, ?_, hside⟩
    have hportEqual :
        (diagram.gluePairOpen first second hdistinct hopen).portFlag
            vertex port =
          (diagram.gluePairOpen first second hdistinct hopen).portFlag
            ((Equiv.refl (Fin code.vertexCount)).symm vertex) port := by
      rfl
    simp only [ofHalfEdge, Equiv.symm_apply_apply]
    exact congrArg
      (code.survivingFlagEquiv hwell first second hdistinct)
      (hpair.trans hportEqual)
  simpa [gluePair, hopen, BoundaryEndColour, diagram,
    structuralDiagram, ShapeCode.denote, ofHalfEdge,
    boundaryEquiv, old] using hpresentation

end Undec.Core.Holant.Diagram.ShapeCode
