module

public import Undec.Core.Holant.Diagram.CodePresentation
public import Undec.Core.Holant.Diagram.Glue
public import Undec.Core.Holant.Encoding.FinRemoval
public import Undec.Core.Holant.Encoding.IndexRemovalCorrectness

/-!
# Canonical pair gluing on dependent shape codes

This module presents semantic pair gluing as a canonical dependent
`ShapeCode`.  The semantic glued diagram already proves the pairing, port,
and boundary invariants; explicit order-preserving survivor equivalences
turn its flag and boundary subtypes into `Fin` ranges.

Raw-table correspondence and parser preservation are separate theorems in a
later module.  The operation here therefore fixes the dependent target
without importing external syntax.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Encoding.FinRemoval

/-- A well-formed dependent shape has injective boundary flags. -/
theorem boundaryFlag_injective
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    Function.Injective code.boundaryFlag := by
  intro first second heq
  have hfirst := hwellFormed.attach_boundaryFlag first
  have hsecond := hwellFormed.attach_boundaryFlag second
  rw [heq, hsecond] at hfirst
  exact (Sum.inr.inj hfirst).symm

/-- The two selected boundary flags are distinct whenever their boundary
positions are distinct. -/
theorem selectedBoundaryFlags_ne
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    code.boundaryFlag first ≠ code.boundaryFlag second :=
  fun heq =>
    hdistinct
      (code.boundaryFlag_injective hwellFormed heq)

/-- Canonical order-preserving equivalence for flags surviving the selected
boundary flags. -/
def survivingFlagEquiv
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    {flag : Fin code.flagCount //
      flag ≠ code.boundaryFlag first ∧
        flag ≠ code.boundaryFlag second} ≃
      Fin (code.flagCount - 2) :=
  removeTwoEquivOfDistinct
    (code.boundaryFlag first)
    (code.boundaryFlag second)
    (code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct)

/-- Erasing proofs from canonical surviving-flag compression gives exactly
the proof-free numeric compression used by raw tables. -/
theorem survivingFlagEquiv_val
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (flag :
      {candidate : Fin code.flagCount //
        candidate ≠ code.boundaryFlag first ∧
          candidate ≠ code.boundaryFlag second}) :
    (code.survivingFlagEquiv hwellFormed
        first second hdistinct flag).val =
      Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val
        flag.val.val := by
  exact
    Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      flag

/-- Expanding and then proof-free-compressing a canonical surviving flag
recovers the new flag value. -/
theorem survivingFlagEquiv_symm_compress
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (flag : Fin (code.flagCount - 2)) :
    Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val
        ((code.survivingFlagEquiv hwellFormed
          first second hdistinct).symm flag).val.val =
      flag.val := by
  exact
    Undec.Core.Holant.Encoding.IndexRemoval.compressTwo_removeTwoEquivOfDistinct_symm_val
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      flag

/-- Erasing the proof-carrying survivor attachment in the structural
diagram recovers the original dependent-code attachment.  This theorem is
the narrow interface between the semantic `SurvivingFlag` abbreviation and
the explicit finite subtype used by table-correctness proofs. -/
theorem structuralDiagram_glueAttach_spec
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (flag :
      {candidate : Fin code.flagCount //
        candidate ≠ code.boundaryFlag first ∧
          candidate ≠ code.boundaryFlag second}) :
    ((code.structuralDiagram hwellFormed).glueAttach
        first second flag).map id Subtype.val =
      code.attach flag.val := by
  simpa [structuralDiagram] using
    HalfEdge.glueAttach_spec
      (code.structuralDiagram hwellFormed) first second flag

/-- Canonical dependent shape-code pair gluing. -/
@[reducible]
def gluePair
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) : ShapeCode :=
  let diagram := structuralDiagram code hwellFormed
  let flagEquiv :=
    survivingFlagEquiv code hwellFormed
      first second hdistinct
  let boundaryEquiv :=
    removeTwoEquivOfDistinct first second hdistinct
  { flagCount := code.flagCount - 2
    vertexCount := code.vertexCount
    boundaryCount := code.boundaryCount - 2
    attach := fun flag =>
      (diagram.glueAttach first second
        (flagEquiv.symm flag)).map
          (Equiv.refl (Fin code.vertexCount)) boundaryEquiv
    pairing := fun flag =>
      if hclosed :
          code.pairing (code.boundaryFlag first) =
            code.boundaryFlag second then
        flagEquiv
          ((diagram.gluePairClosed
            first second hclosed).pairing
              (flagEquiv.symm flag))
      else
        flagEquiv
          ((diagram.gluePairOpen
            first second hdistinct hclosed).pairing
              (flagEquiv.symm flag))
    arity := fun vertex =>
      diagram.arity
        ((Equiv.refl (Fin code.vertexCount)).symm vertex)
    portFlag := fun vertex port =>
      if hclosed :
          code.pairing (code.boundaryFlag first) =
            code.boundaryFlag second then
        flagEquiv
          ((diagram.gluePairClosed
            first second hclosed).portFlag
              ((Equiv.refl
                (Fin code.vertexCount)).symm vertex) port)
      else
        flagEquiv
          ((diagram.gluePairOpen
            first second hdistinct hclosed).portFlag
              ((Equiv.refl
                (Fin code.vertexCount)).symm vertex) port)
    boundaryFlag := fun boundary =>
      flagEquiv
        (diagram.glueBoundaryFlag first second
          (boundaryEquiv.symm boundary))
    circles :=
      if code.pairing (code.boundaryFlag first) =
          code.boundaryFlag second then
        code.circles + 1
      else
        code.circles }

/-- In the closed-edge branch, canonical dependent gluing is exactly the
finite presentation of semantic closed-edge gluing, independently of the
coefficient type and supplied vertex signatures. -/
theorem gluePair_eq_ofHalfEdge_closed
    {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second) :
    code.gluePair hwellFormed first second hdistinct =
      ofHalfEdge
        ((code.denote hwellFormed signature).gluePairClosed
          first second hclosed)
        (survivingFlagEquiv code hwellFormed
          first second hdistinct)
        (Equiv.refl (Fin code.vertexCount))
        (removeTwoEquivOfDistinct first second hdistinct) := by
  unfold gluePair
  simp only [dite_eq_left hclosed, ite_eq_left hclosed]
  simp only [ofHalfEdge, structuralDiagram, ShapeCode.denote]
  congr 1
  funext flag
  congr 1
  apply Function.Injective.sumMap
    (Equiv.refl (Fin code.vertexCount)).injective
    Subtype.val_injective
  exact
    (HalfEdge.glueAttach_spec
      (code.structuralDiagram hwellFormed)
      first second
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm flag)).trans
      (HalfEdge.glueAttach_spec
        (code.denote hwellFormed signature)
        first second
        ((code.survivingFlagEquiv hwellFormed
          first second hdistinct).symm flag)).symm

/-- In the open-edge branch, canonical dependent gluing is exactly the
finite presentation of semantic far-end rewiring. -/
theorem gluePair_eq_ofHalfEdge_open
    {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hopen :
      code.pairing (code.boundaryFlag first) ≠
        code.boundaryFlag second) :
    code.gluePair hwellFormed first second hdistinct =
      ofHalfEdge
        ((code.denote hwellFormed signature).gluePairOpen
          first second hdistinct hopen)
        (survivingFlagEquiv code hwellFormed
          first second hdistinct)
        (Equiv.refl (Fin code.vertexCount))
        (removeTwoEquivOfDistinct first second hdistinct) := by
  unfold gluePair
  simp only [dite_eq_right hopen, ite_eq_right hopen]
  simp only [ofHalfEdge, structuralDiagram, ShapeCode.denote]
  congr 1
  funext flag
  congr 1
  apply Function.Injective.sumMap
    (Equiv.refl (Fin code.vertexCount)).injective
    Subtype.val_injective
  exact
    (HalfEdge.glueAttach_spec
      (code.structuralDiagram hwellFormed)
      first second
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm flag)).trans
      (HalfEdge.glueAttach_spec
        (code.denote hwellFormed signature)
        first second
        ((code.survivingFlagEquiv hwellFormed
          first second hdistinct).symm flag)).symm

/-- Canonical dependent pair gluing preserves the complete shape
invariant. -/
theorem gluePair_wellFormed
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).WellFormed :=
  by
    by_cases hclosed :
        code.pairing (code.boundaryFlag first) =
          code.boundaryFlag second
    · have hcode :
          code.gluePair hwellFormed first second hdistinct =
            ofHalfEdge
              ((structuralDiagram code hwellFormed).gluePairClosed
                first second hclosed)
              (survivingFlagEquiv code hwellFormed
                first second hdistinct)
              (Equiv.refl (Fin code.vertexCount))
              (removeTwoEquivOfDistinct
                first second hdistinct) := by
        unfold gluePair
        simp only [dite_eq_left hclosed, ite_eq_left hclosed]
      rw [hcode]
      exact
        ofHalfEdge_wellFormed
          ((structuralDiagram code hwellFormed).gluePairClosed
            first second hclosed)
          (survivingFlagEquiv code hwellFormed
            first second hdistinct)
          (Equiv.refl (Fin code.vertexCount))
          (removeTwoEquivOfDistinct first second hdistinct)
    · have hcode :
          code.gluePair hwellFormed first second hdistinct =
            ofHalfEdge
              ((structuralDiagram code hwellFormed).gluePairOpen
                first second hdistinct hclosed)
              (survivingFlagEquiv code hwellFormed
                first second hdistinct)
              (Equiv.refl (Fin code.vertexCount))
              (removeTwoEquivOfDistinct
                first second hdistinct) := by
        unfold gluePair
        simp only [dite_eq_right hclosed, ite_eq_right hclosed]
      rw [hcode]
      exact
        ofHalfEdge_wellFormed
          ((structuralDiagram code hwellFormed).gluePairOpen
            first second hdistinct hclosed)
          (survivingFlagEquiv code hwellFormed
            first second hdistinct)
          (Equiv.refl (Fin code.vertexCount))
          (removeTwoEquivOfDistinct first second hdistinct)

@[simp]
theorem gluePair_flagCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).flagCount =
        code.flagCount - 2 :=
  by
    rfl

@[simp]
theorem gluePair_vertexCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).vertexCount =
        code.vertexCount :=
  by
    rfl

@[simp]
theorem gluePair_boundaryCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).boundaryCount =
        code.boundaryCount - 2 :=
  by
    rfl

/-- Gluing leaves every vertex arity unchanged. -/
@[simp]
theorem gluePair_arity
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (vertex : Fin code.vertexCount) :
    (code.gluePair hwellFormed
      first second hdistinct).arity vertex =
        code.arity vertex := by
  rfl

/-- Ordered port flags are relabelled by canonical proof-free flag
compression. -/
theorem gluePair_portFlag_val
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    ((code.gluePair hwellFormed first second hdistinct).portFlag
      vertex port).val =
      Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val
        (code.portFlag vertex port).val := by
  by_cases hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second
  · simp only [gluePair, dite_eq_left hclosed]
    apply survivingFlagEquiv_val
  · simp only [gluePair, dite_eq_right hclosed]
    apply survivingFlagEquiv_val

/-- Boundary flags are obtained by expanding the new boundary position and
then canonically compressing its old flag. -/
theorem gluePair_boundaryFlag_val
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (boundary : Fin (code.boundaryCount - 2)) :
    ((code.gluePair hwellFormed first second hdistinct).boundaryFlag
      boundary).val =
      Undec.Core.Holant.Encoding.IndexRemoval.compressTwo
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val
        (code.boundaryFlag
          ((removeTwoEquivOfDistinct
            first second hdistinct).symm boundary).val).val := by
  apply survivingFlagEquiv_val

/-- The dependent code uses exactly the semantic circle convention. -/
theorem gluePair_circles
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).circles =
      if code.pairing (code.boundaryFlag first) =
          code.boundaryFlag second then
        code.circles + 1
      else
        code.circles := by
  rfl

end Undec.Core.Holant.Diagram.ShapeCode
