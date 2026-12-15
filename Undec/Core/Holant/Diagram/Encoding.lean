module

public import Undec.Core.Holant.Diagram.Code
public import Undec.Core.Holant.Diagram.RawEncoding

/-!
# Typed-to-raw half-edge encoding

This module bridges dependent `ShapeCode` values to the proof-free external
tables defined in `Undec.Core.Holant.Diagram.RawEncoding`. Attachments use an even/odd
tag, all finite indices are erased to their natural representatives, and the
result is proved to satisfy first-stage table validation.

Parsing raw tables back into dependent codes is a separate obligation in
`Undec.Core.Holant.Diagram.Parse`.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

namespace RawShapeCode

/-- Encode an internal-vertex attachment as `2v` and a boundary attachment
as `2b+1`. -/
def attachmentCode {vertexCount boundaryCount : ℕ} :
    Fin vertexCount ⊕ Fin boundaryCount → ℕ
  | Sum.inl vertex => 2 * vertex.val
  | Sum.inr boundary => 2 * boundary.val + 1

/-- Convert a typed numeric shape into unchecked serialisable tables.

Attachments use `attachmentCode`; all other finite indices are erased to
their canonical natural representatives. -/
def ofShapeCode (code : ShapeCode) : RawShapeCode where
  flagCount := code.flagCount
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach :=
    (List.ofFn code.attach).map attachmentCode
  pairing := (List.ofFn code.pairing).map Fin.val
  arity := List.ofFn code.arity
  portFlag :=
    List.ofFn fun vertex =>
      (List.ofFn (code.portFlag vertex)).map Fin.val
  boundaryFlag := (List.ofFn code.boundaryFlag).map Fin.val
  circles := code.circles

@[simp]
theorem ofShapeCode_flagCount (code : ShapeCode) :
    (ofShapeCode code).flagCount = code.flagCount :=
  rfl

@[simp]
theorem ofShapeCode_vertexCount (code : ShapeCode) :
    (ofShapeCode code).vertexCount = code.vertexCount :=
  rfl

@[simp]
theorem ofShapeCode_boundaryCount (code : ShapeCode) :
    (ofShapeCode code).boundaryCount = code.boundaryCount :=
  rfl

@[simp]
theorem ofShapeCode_attach_length (code : ShapeCode) :
    (ofShapeCode code).attach.length = code.flagCount := by
  simp [ofShapeCode]

@[simp]
theorem ofShapeCode_pairing_length (code : ShapeCode) :
    (ofShapeCode code).pairing.length = code.flagCount := by
  simp [ofShapeCode]

@[simp]
theorem ofShapeCode_arity_length (code : ShapeCode) :
    (ofShapeCode code).arity.length = code.vertexCount := by
  simp [ofShapeCode]

@[simp]
theorem ofShapeCode_portFlag_length (code : ShapeCode) :
    (ofShapeCode code).portFlag.length = code.vertexCount := by
  simp [ofShapeCode]

@[simp]
theorem ofShapeCode_boundaryFlag_length (code : ShapeCode) :
    (ofShapeCode code).boundaryFlag.length = code.boundaryCount := by
  simp [ofShapeCode]

/-- Serialising a dependent shape always produces tables whose lengths and
numeric entries pass the first validation stage. -/
theorem ofShapeCode_tablesWellSized (code : ShapeCode) :
    (ofShapeCode code).TablesWellSized := by
  constructor
  · exact ofShapeCode_attach_length code
  · intro entry hentry
    rcases List.mem_map.mp hentry with
      ⟨attachment, _, rfl⟩
    cases attachment with
    | inl vertex =>
        change
          ((2 * vertex.val) % 2 = 0 ∧
              (2 * vertex.val) / 2 < code.vertexCount) ∨
            ((2 * vertex.val) % 2 = 1 ∧
              (2 * vertex.val) / 2 < code.boundaryCount)
        left
        constructor
        · omega
        · omega
    | inr boundary =>
        change
          ((2 * boundary.val + 1) % 2 = 0 ∧
              (2 * boundary.val + 1) / 2 < code.vertexCount) ∨
            ((2 * boundary.val + 1) % 2 = 1 ∧
              (2 * boundary.val + 1) / 2 < code.boundaryCount)
        right
        constructor
        · omega
        · omega
  · constructor
    · exact ofShapeCode_pairing_length code
    · intro entry hentry
      rcases List.mem_map.mp hentry with ⟨flag, _, rfl⟩
      exact flag.isLt
  · exact
      ⟨ofShapeCode_arity_length code,
        ofShapeCode_portFlag_length code⟩
  · intro entry hentry
    rw [List.mem_iff_getElem] at hentry
    rcases hentry with ⟨index, hindex, hentry⟩
    subst entry
    simp only [List.getElem_zip, ofShapeCode, List.getElem_ofFn]
    constructor
    · simp
    · intro flag hflag
      rcases List.mem_map.mp hflag with ⟨portFlag, _, rfl⟩
      exact portFlag.isLt
  · constructor
    · exact ofShapeCode_boundaryFlag_length code
    · intro entry hentry
      rcases List.mem_map.mp hentry with ⟨flag, _, rfl⟩
      exact flag.isLt

end RawShapeCode

end Undec.Core.Holant.Diagram
