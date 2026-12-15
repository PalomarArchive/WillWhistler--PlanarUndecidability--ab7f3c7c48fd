module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Diagram.RawGlue
public import Undec.Core.Holant.Encoding.IndexRemovalCorrectness

/-!
# Raw/dependent pair-gluing correspondence

This module proves that canonical raw pair gluing emits exactly the
serialisation of canonical dependent pair gluing.  Parser preservation and
semantic denotation are corollaries developed after this exact table-level
bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Boundary lookup in a serialised dependent shape recovers the original
finite flag value. -/
@[simp]
theorem boundaryFlagIndex_ofShapeCode
    (code : ShapeCode)
    (boundary : Fin code.boundaryCount) :
    (ofShapeCode code).boundaryFlagIndex boundary.val =
      (code.boundaryFlag boundary).val := by
  simp [boundaryFlagIndex, ofShapeCode]

/-- Pairing lookup in a serialised dependent shape recovers the original
finite partner value. -/
@[simp]
theorem partnerIndex_ofShapeCode
    (code : ShapeCode)
    (flag : Fin code.flagCount) :
    (ofShapeCode code).partnerIndex flag.val =
      (code.pairing flag).val := by
  simp [partnerIndex, ofShapeCode]

/-- Encoding an attachment after canonical boundary-survivor reindexing is
exactly raw odd-tag compression; internal-vertex tags are unchanged. -/
theorem attachmentCode_map_removeTwo
    {vertexCount boundaryCount : ℕ}
    (first second : Fin boundaryCount)
    (hdistinct : first ≠ second)
    (attachment :
      Fin vertexCount ⊕
        {boundary : Fin boundaryCount //
          boundary ≠ first ∧ boundary ≠ second}) :
    attachmentCode
        (attachment.map
          (Equiv.refl (Fin vertexCount))
          (Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct)) =
      compressBoundaryAttachment first.val second.val
        (attachmentCode
          (attachment.map id Subtype.val)) := by
  cases attachment with
  | inl vertex =>
      simp [attachmentCode,
        compressBoundaryAttachment]
  | inr boundary =>
      simp [attachmentCode,
        compressBoundaryAttachment,
        Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
      congr 1
      omega

/-- The complete raw attachment table of dependent pair gluing has exactly
the table transformation fixed by `RawShapeCode.gluePair`. -/
private theorem gluePair_attachTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (List.ofFn fun flag =>
        ((code.structuralDiagram hwellFormed).glueAttach
          first second
          ((code.survivingFlagEquiv hwellFormed
            first second hdistinct).symm flag)).map
          (Equiv.refl (Fin code.vertexCount))
          (Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct)).map
      attachmentCode =
    (eraseTwo
        ((List.ofFn code.attach).map attachmentCode)
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val).map
      (compressBoundaryAttachment first.val second.val) := by
  rw [eraseTwo_map]
  rw [Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo_ofFn
    code.attach
    (code.boundaryFlag first)
    (code.boundaryFlag second)
    (code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct)]
  simp only [List.map_ofFn]
  congr 1
  funext flag
  simp only [Function.comp_apply]
  have hattachment :=
    ShapeCode.structuralDiagram_glueAttach_spec
      code hwellFormed first second
        ((code.survivingFlagEquiv hwellFormed
          first second hdistinct).symm flag)
  simp only [ShapeCode.structuralDiagram] at hattachment ⊢
  rw [attachmentCode_map_removeTwo]
  rw [hattachment]
  rfl

/-- The pairing entry of dependent pair gluing is exactly raw rewiring
followed by canonical flag compression.  The statement deliberately exposes
all four old indices, so an auditor can compare it directly with
`RawShapeCode.rewirePartner`. -/
theorem gluePair_pairing_val
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (flag : Fin (code.flagCount - 2)) :
    ((code.gluePair hwellFormed
        first second hdistinct).pairing flag).val =
      compressTwo
        (code.boundaryFlag first).val
        (code.boundaryFlag second).val
        (rewirePartner
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val
          (code.pairing (code.boundaryFlag first)).val
          (code.pairing (code.boundaryFlag second)).val
          (code.pairing
            ((code.survivingFlagEquiv hwellFormed
              first second hdistinct).symm flag).val).val) := by
  let oldFlag :=
    (code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm flag
  by_cases hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second
  · have hreverse :
        code.pairing (code.boundaryFlag second) =
          code.boundaryFlag first := by
      rw [← hclosed]
      exact hwellFormed.pairing_involutive
        (code.boundaryFlag first)
    have hnotFirst :
        code.pairing oldFlag.val ≠
          code.boundaryFlag first := by
      intro hpartner
      apply oldFlag.prop.2
      calc
        oldFlag.val =
            code.pairing (code.pairing oldFlag.val) :=
          (hwellFormed.pairing_involutive oldFlag.val).symm
        _ = code.pairing (code.boundaryFlag first) := by
          rw [hpartner]
        _ = code.boundaryFlag second := hclosed
    have hnotSecond :
        code.pairing oldFlag.val ≠
          code.boundaryFlag second := by
      intro hpartner
      apply oldFlag.prop.1
      calc
        oldFlag.val =
            code.pairing (code.pairing oldFlag.val) :=
          (hwellFormed.pairing_involutive oldFlag.val).symm
        _ = code.pairing (code.boundaryFlag second) := by
          rw [hpartner]
        _ = code.boundaryFlag first := hreverse
    have hnotFirstVal :
        (code.pairing oldFlag.val).val ≠
          (code.boundaryFlag first).val :=
      fun h => hnotFirst (Fin.ext h)
    have hnotSecondVal :
        (code.pairing oldFlag.val).val ≠
          (code.boundaryFlag second).val :=
      fun h => hnotSecond (Fin.ext h)
    simp only [ShapeCode.gluePair, dite_eq_left hclosed]
    rw [ShapeCode.survivingFlagEquiv_val]
    simp [rewirePartner, hnotFirstVal, hnotSecondVal, oldFlag]
  · simp only [ShapeCode.gluePair, dite_eq_right hclosed]
    simp only [ShapeCode.structuralDiagram]
    rw [ShapeCode.survivingFlagEquiv_val]
    congr 1
    unfold HalfEdge.rewire rewirePartner
    by_cases hfirst :
        (code.pairing oldFlag.val).val =
          (code.boundaryFlag first).val
    · have hfirstFin :
          code.pairing oldFlag.val =
            code.boundaryFlag first :=
        Fin.ext hfirst
      simp only [oldFlag] at hfirst hfirstFin ⊢
      simp only [dite_eq_left hfirstFin, ite_eq_left hfirst]
    · by_cases hsecond :
          (code.pairing oldFlag.val).val =
            (code.boundaryFlag second).val
      · have hfirstFin :
            code.pairing oldFlag.val ≠
              code.boundaryFlag first :=
          fun h => hfirst (congrArg Fin.val h)
        have hsecondFin :
            code.pairing oldFlag.val =
              code.boundaryFlag second :=
          Fin.ext hsecond
        simp only [oldFlag] at hfirst hsecond hfirstFin hsecondFin ⊢
        simp only [dite_eq_right hfirstFin, dite_eq_left hsecondFin,
          ite_eq_right hfirst, ite_eq_left hsecond]
      · have hfirstFin :
            code.pairing oldFlag.val ≠
              code.boundaryFlag first :=
          fun h => hfirst (congrArg Fin.val h)
        have hsecondFin :
            code.pairing oldFlag.val ≠
              code.boundaryFlag second :=
          fun h => hsecond (congrArg Fin.val h)
        simp only [oldFlag] at hfirst hsecond hfirstFin hsecondFin ⊢
        simp only [dite_eq_right hfirstFin, dite_eq_right hsecondFin,
          ite_eq_right hfirst, ite_eq_right hsecond]

/-- The complete serialised pairing table of dependent pair gluing is
exactly deletion, raw rewiring, and compression in that order. -/
private theorem gluePair_pairingTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (List.ofFn
        (code.gluePair hwellFormed
          first second hdistinct).pairing).map Fin.val =
      (eraseTwo
          (((List.ofFn code.pairing).map Fin.val).map
            (rewirePartner
              (code.boundaryFlag first).val
              (code.boundaryFlag second).val
              (code.pairing (code.boundaryFlag first)).val
              (code.pairing (code.boundaryFlag second)).val))
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val).map
        (compressTwo
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val) := by
  rw [eraseTwo_map]
  rw [eraseTwo_map]
  rw [Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo_ofFn
    code.pairing
    (code.boundaryFlag first)
    (code.boundaryFlag second)
    (code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct)]
  simp only [List.map_ofFn]
  congr 1
  funext flag
  exact gluePair_pairing_val
    code hwellFormed first second hdistinct flag

/-- The encoded attachment field of dependent pair gluing is the raw
attachment transformation. -/
private theorem gluePair_attachTable_encoded
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (List.ofFn
        (code.gluePair hwellFormed
          first second hdistinct).attach).map attachmentCode =
      (eraseTwo
          ((List.ofFn code.attach).map attachmentCode)
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val).map
        (compressBoundaryAttachment first.val second.val) := by
  exact gluePair_attachTable
    code hwellFormed first second hdistinct

/-- Gluing preserves the arity table literally. -/
private theorem gluePair_arityTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    List.ofFn
        (code.gluePair hwellFormed
          first second hdistinct).arity =
      List.ofFn code.arity := by
  rfl

/-- Every encoded port row is obtained by applying canonical flag
compression entrywise. -/
private theorem gluePair_portFlagTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (List.ofFn fun vertex =>
        (List.ofFn
          ((code.gluePair hwellFormed
            first second hdistinct).portFlag vertex)).map Fin.val) =
      (List.ofFn fun vertex =>
        (List.ofFn (code.portFlag vertex)).map Fin.val).map
          (List.map
            (compressTwo
              (code.boundaryFlag first).val
              (code.boundaryFlag second).val)) := by
  rw [List.map_ofFn]
  congr 1
  funext vertex
  simp only [Function.comp_apply, List.map_ofFn]
  congr 1
  funext port
  exact ShapeCode.gluePair_portFlag_val
    code hwellFormed first second hdistinct vertex port

/-- The encoded boundary table deletes the two named boundary rows and
compresses every surviving flag index. -/
private theorem gluePair_boundaryFlagTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (List.ofFn
        (code.gluePair hwellFormed
          first second hdistinct).boundaryFlag).map Fin.val =
      (eraseTwo
          ((List.ofFn code.boundaryFlag).map Fin.val)
          first.val second.val).map
        (compressTwo
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val) := by
  rw [eraseTwo_map]
  rw [Undec.Core.Holant.Encoding.IndexRemoval.eraseTwo_ofFn
    code.boundaryFlag first second hdistinct]
  simp only [List.map_ofFn]
  congr 1
  funext boundary
  exact ShapeCode.gluePair_boundaryFlag_val
    code hwellFormed first second hdistinct boundary

/-- The finite equality test used by dependent gluing and the natural-value
test used by raw gluing make the same circle decision. -/
private theorem gluePair_circles_raw
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwellFormed
      first second hdistinct).circles =
      if (code.pairing (code.boundaryFlag first)).val =
          (code.boundaryFlag second).val then
        code.circles + 1
      else
        code.circles := by
  rw [ShapeCode.gluePair_circles]
  by_cases hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second
  · simp [hclosed]
  · have hclosedVal :
        (code.pairing (code.boundaryFlag first)).val ≠
          (code.boundaryFlag second).val :=
      fun h => hclosed (Fin.ext h)
    simp [hclosed, hclosedVal]

/-- Canonical raw pair gluing emits exactly the serialisation of canonical
dependent pair gluing.  This is the principal table-level correspondence
theorem: it compares the two proof architectures by literal raw-record
equality, not merely by semantic isomorphism. -/
theorem ofShapeCode_gluePair
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    ofShapeCode
        (code.gluePair hwellFormed first second hdistinct) =
      (ofShapeCode code).gluePair first.val second.val := by
  unfold RawShapeCode.gluePair
  simp only [boundaryFlagIndex_ofShapeCode,
    partnerIndex_ofShapeCode]
  unfold ofShapeCode
  congr 1
  · exact gluePair_attachTable_encoded
      code hwellFormed first second hdistinct
  · exact gluePair_pairingTable
      code hwellFormed first second hdistinct
  · exact gluePair_portFlagTable
      code hwellFormed first second hdistinct
  · exact gluePair_boundaryFlagTable
      code hwellFormed first second hdistinct
  · exact gluePair_circles_raw
      code hwellFormed first second hdistinct

end Undec.Core.Holant.Diagram.RawShapeCode
