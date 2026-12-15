module

public import Undec.Core.Holant.Diagram.CodeVertexExcision
public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Diagram.RawVertexExcision
public import Undec.Core.Holant.Encoding.IndexRemovalCorrectness
public import Mathlib.Data.List.FinRange

/-!
# Raw/dependent vertex-excision correspondence

This module proves that canonical raw vertex excision emits exactly the
serialisation of canonical dependent vertex excision.  The comparison is
literal equality of every raw table, not merely semantic isomorphism.

Parser preservation and proof-level effectivity are downstream corollaries;
evaluation remains in the independent dependent denotation slice.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- The selected port row in a serialised dependent code is exactly the
ordered list of that vertex's finite flag values. -/
@[simp]
theorem vertexPortRow_ofShapeCode
    (code : ShapeCode) (removed : Fin code.vertexCount) :
    (ofShapeCode code).vertexPortRow removed.val =
      (List.ofFn (code.portFlag removed)).map Fin.val := by
  simp [vertexPortRow, ofShapeCode]

/-- In a well-formed dependent code, searching the selected raw port row
for one of its ordered flags recovers exactly that port index. -/
theorem idxOf_vertexPortRow_ofShapeCode
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (port : Fin (code.arity removed)) :
    ((ofShapeCode code).vertexPortRow removed.val).idxOf
        (code.portFlag removed port).val =
      port.val := by
  rw [vertexPortRow_ofShapeCode, List.map_ofFn]
  have hinjective :
      Function.Injective
        (Fin.val ∘ code.portFlag removed) := by
    intro first second heq
    exact
      hwellFormed.portFlag_injective removed
        (Fin.ext heq)
  have hnodup :
      (List.ofFn
        (Fin.val ∘ code.portFlag removed)).Nodup :=
    List.nodup_ofFn_ofInjective hinjective
  simpa using
    hnodup.idxOf_getElem port.val (by simp)

/-- Encoding one attachment after dependent vertex excision is exactly the
proof-free raw attachment transformation. -/
private theorem attachmentCode_exciseVertex
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (flag : Fin code.flagCount) :
    attachmentCode
        ((code.exciseVertex hwellFormed removed).attach flag) =
      (ofShapeCode code).exciseAttachment
        removed.val flag.val
        (attachmentCode (code.attach flag)) := by
  cases hattach : code.attach flag with
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwellFormed.portFlag_complete vertex flag hattach
      rw [← hport]
      by_cases hremoved : vertex = removed
      · subst vertex
        have hnew :=
          (code.exciseVertex_wellFormed
            hwellFormed removed).attach_boundaryFlag
              (Fin.natAdd code.boundaryCount port)
        rw [code.exciseVertex_boundaryFlag_port
          hwellFormed removed port] at hnew
        rw [hnew]
        unfold exciseAttachment
        rw [ite_eq_left (by simp [attachmentCode])]
        rw [ite_eq_left (by simp [attachmentCode])]
        rw [idxOf_vertexPortRow_ofShapeCode
          code hwellFormed removed port]
        simp [attachmentCode]
      · let surviving :
            {oldVertex : Fin code.vertexCount //
              oldVertex ≠ removed} :=
          ⟨vertex, hremoved⟩
        have hsemantic :
            ((code.structuralDiagram hwellFormed).exciseVertex
                removed).attach
                (code.portFlag vertex port) =
              Sum.inl surviving := by
          have hportFlag :
              ((code.structuralDiagram hwellFormed).exciseVertex
                  removed).portFlag surviving port =
                code.portFlag vertex port :=
            rfl
          rw [← hportFlag]
          exact
            ((code.structuralDiagram hwellFormed).exciseVertex
              removed).attach_portFlag surviving port
        have hsemanticRefl :
            ((code.structuralDiagram hwellFormed).exciseVertex
                removed).attach
                ((Equiv.refl (Fin code.flagCount)).symm
                  (code.portFlag vertex port)) =
              Sum.inl surviving :=
          hsemantic
        have hmapped :=
          congrArg
            (fun attachment :
                {oldVertex : Fin code.vertexCount //
                    oldVertex ≠ removed} ⊕
                  (Fin code.boundaryCount ⊕
                    Fin (code.arity removed)) =>
              attachment.map
                (code.survivingVertexEquiv removed)
                finSumFinEquiv)
            hsemanticRefl
        have hnewAttach :
            (code.exciseVertex hwellFormed removed).attach
                (code.portFlag vertex port) =
              Sum.inl
                (code.survivingVertexEquiv
                  removed surviving) :=
          hmapped
        rw [hnewAttach]
        unfold exciseAttachment
        rw [ite_eq_left (by simp [attachmentCode])]
        have hvertexVal : vertex.val ≠ removed.val :=
          fun heq => hremoved (Fin.ext heq)
        rw [ite_eq_right (by
          simpa [attachmentCode] using hvertexVal)]
        simp only [attachmentCode]
        have hdivide :
            2 * vertex.val / 2 = vertex.val := by
          omega
        have hcompress :
            (code.survivingVertexEquiv
              removed surviving).val =
              compressOne removed.val vertex.val := by
          unfold ShapeCode.survivingVertexEquiv
          exact
            Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val
              removed surviving
        rw [hdivide, hcompress]
  | inr boundary =>
      have hflag :=
        hwellFormed.boundaryFlag_complete
          boundary flag hattach
      subst flag
      have hnew :=
        (code.exciseVertex_wellFormed
          hwellFormed removed).attach_boundaryFlag
            (Fin.castAdd (code.arity removed) boundary)
      rw [code.exciseVertex_boundaryFlag_old
        hwellFormed removed boundary] at hnew
      rw [hnew]
      unfold exciseAttachment
      rw [ite_eq_right (by simp [attachmentCode])]
      simp [attachmentCode]

/-- The complete encoded attachment table of dependent excision is exactly
the indexed raw attachment transformation. -/
private theorem exciseVertex_attachTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (List.ofFn
        (code.exciseVertex hwellFormed
          removed).attach).map attachmentCode =
      ((List.ofFn code.attach).map attachmentCode).mapIdx
        ((ofShapeCode code).exciseAttachment removed.val) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn,
      List.length_mapIdx,
      ShapeCode.exciseVertex_flagCount]
  · intro position hleft hright
    have hposition : position < code.flagCount := by
      simpa only [List.length_map, List.length_ofFn,
        ShapeCode.exciseVertex_flagCount] using hleft
    let flag : Fin code.flagCount :=
      ⟨position, hposition⟩
    simp only [List.getElem_map, List.getElem_ofFn,
      List.getElem_mapIdx]
    change
      attachmentCode
          ((code.exciseVertex hwellFormed
            removed).attach flag) =
        (ofShapeCode code).exciseAttachment
          removed.val flag.val
          (attachmentCode (code.attach flag))
    exact attachmentCode_exciseVertex
      code hwellFormed removed flag

/-- The dependent excision arity table is proof-free one-position
deletion of the old arity table. -/
private theorem exciseVertex_arityTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    List.ofFn
        (code.exciseVertex hwellFormed removed).arity =
      eraseOne (List.ofFn code.arity) removed.val := by
  rw [eraseOne_ofFn]
  rfl

/-- The dependent excision port table is proof-free one-position deletion
of the old ordered port table. -/
private theorem exciseVertex_portFlagTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (List.ofFn fun vertex =>
        (List.ofFn
          ((code.exciseVertex hwellFormed
            removed).portFlag vertex)).map Fin.val) =
      eraseOne
        (List.ofFn fun vertex =>
          (List.ofFn (code.portFlag vertex)).map Fin.val)
        removed.val := by
  rw [eraseOne_ofFn]
  rfl

/-- The dependent excision boundary table is the old boundary table
followed by the removed vertex's ordered port flags. -/
private theorem exciseVertex_boundaryFlagTable
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    (List.ofFn
        (code.exciseVertex hwellFormed
          removed).boundaryFlag).map Fin.val =
      (List.ofFn code.boundaryFlag).map Fin.val ++
        (List.ofFn (code.portFlag removed)).map Fin.val := by
  rw [List.map_ofFn, List.ofFn_add]
  simp only [Function.comp_apply, List.map_ofFn]
  congr 1
  · congr 1
    funext boundary
    exact congrArg Fin.val
      (code.exciseVertex_boundaryFlag_old
        hwellFormed removed boundary)
  · congr 1
    funext port
    exact congrArg Fin.val
      (code.exciseVertex_boundaryFlag_port
        hwellFormed removed port)

/-- Canonical raw vertex excision emits exactly the serialisation of
canonical dependent vertex excision. -/
theorem ofShapeCode_exciseVertex
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    ofShapeCode
        (code.exciseVertex hwellFormed removed) =
      (ofShapeCode code).exciseVertex removed.val := by
  have hrow :=
    vertexPortRow_ofShapeCode code removed
  have hrowLength :
      ((ofShapeCode code).vertexPortRow
        removed.val).length =
        code.arity removed := by
    rw [hrow]
    simp
  unfold RawShapeCode.exciseVertex
  unfold ofShapeCode
  congr 1
  · calc
      (code.exciseVertex hwellFormed
          removed).boundaryCount =
          code.boundaryCount + code.arity removed :=
        rfl
      _ =
          code.boundaryCount +
            ((ofShapeCode code).vertexPortRow
              removed.val).length :=
        congrArg (code.boundaryCount + ·)
          hrowLength.symm
  · exact exciseVertex_attachTable
      code hwellFormed removed
  · exact exciseVertex_arityTable
      code hwellFormed removed
  · exact exciseVertex_portFlagTable
      code hwellFormed removed
  · exact
      (exciseVertex_boundaryFlagTable
        code hwellFormed removed).trans
        (congrArg
          ((List.ofFn code.boundaryFlag).map
            Fin.val ++ ·)
          hrow.symm)

end Undec.Core.Holant.Diagram.RawShapeCode
