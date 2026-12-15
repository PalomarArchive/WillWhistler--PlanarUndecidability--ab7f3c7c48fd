module

public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Encoding.Table

/-!
# Validated parsing of raw half-edge tables

Parsing has two explicit stages. `RawShapeCode.TablesWellSized` supplies the
proofs needed to turn natural-number lists into the dependent finite tables
of `ShapeCode`. The already-decidable `ShapeCode.WellFormed` predicate then
checks involution, fixed-point-freeness, attachment completeness, and ordered
port uniqueness.

No existential search or classical choice constructs the parsed diagram.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Diagram

/-- Decode one attachment table entry after the first validation stage. -/
def decodedAttachment (code : RawShapeCode)
    (hsize : code.TablesWellSized) (flag : Fin code.flagCount) :
    Fin code.vertexCount ⊕ Fin code.boundaryCount :=
  let entry := Encoding.Table.entry code.attach hsize.attachLength flag
  if heven : entry % 2 = 0 then
    Sum.inl
      ⟨entry / 2, by
        have hbounds :=
          hsize.attachBounds entry
            (Encoding.Table.entry_mem code.attach hsize.attachLength flag)
        rcases hbounds with hvertex | hboundary
        · exact hvertex.2
        · omega⟩
  else
    Sum.inr
      ⟨entry / 2, by
        have hbounds :=
          hsize.attachBounds entry
            (Encoding.Table.entry_mem code.attach hsize.attachLength flag)
        rcases hbounds with hvertex | hboundary
        · exact (heven hvertex.1).elim
        · exact hboundary.2⟩

/-- Decoding an attachment emitted by `ofShapeCode` recovers the original
typed attachment. -/
@[simp]
theorem decodedAttachment_ofShapeCode (code : ShapeCode)
    (hsize : (ofShapeCode code).TablesWellSized)
    (flag : Fin code.flagCount) :
    decodedAttachment (ofShapeCode code) hsize flag =
      code.attach flag := by
  unfold decodedAttachment
  cases hattachment : code.attach flag with
  | inl vertex =>
      simp [ofShapeCode, attachmentCode, hattachment,
        Encoding.Table.entry]
  | inr boundary =>
      simp [ofShapeCode, attachmentCode, hattachment,
        Encoding.Table.entry]
      apply Fin.ext
      change (2 * boundary.val + 1) / 2 = boundary.val
      omega

/-- Re-encoding a decoded raw attachment recovers its original table
entry. -/
theorem attachmentCode_decodedAttachment
    (code : RawShapeCode)
    (hsize : code.TablesWellSized)
    (flag : Fin code.flagCount) :
    attachmentCode (code.decodedAttachment hsize flag) =
      Encoding.Table.entry code.attach
        hsize.attachLength flag := by
  simp only [decodedAttachment]
  split
  · rename_i heven
    simp only [attachmentCode]
    omega
  · rename_i hnotEven
    simp only [attachmentCode]
    let entry :=
      Encoding.Table.entry code.attach
        hsize.attachLength flag
    have hbounds :=
      hsize.attachBounds entry
        (Encoding.Table.entry_mem code.attach
          hsize.attachLength flag)
    rcases hbounds with hvertex | hboundary
    · exact (hnotEven hvertex.1).elim
    · omega

/-- The arity and port row selected at a vertex satisfy the row contract
checked by `TablesWellSized`. -/
theorem selectedPortRow_spec (code : RawShapeCode)
    (hsize : code.TablesWellSized) (vertex : Fin code.vertexCount) :
    let arity :=
      Encoding.Table.entry code.arity hsize.vertexTables.1 vertex
    let row :=
      Encoding.Table.entry code.portFlag hsize.vertexTables.2 vertex
    row.length = arity ∧
      ∀ flag ∈ row, flag < code.flagCount := by
  have hzipLength :
      (code.arity.zip code.portFlag).length = code.vertexCount := by
    simp [hsize.vertexTables.1, hsize.vertexTables.2]
  have hindex :
      vertex.val < (code.arity.zip code.portFlag).length := by
    omega
  have hselected :=
    hsize.portRows
      ((code.arity.zip code.portFlag)[vertex.val]'hindex)
      (List.getElem_mem hindex)
  simpa [Encoding.Table.entry, List.getElem_zip] using hselected

/-- The candidate dependent shape obtained from length- and bound-checked
raw tables. This operation does not assume the deeper shape invariants. -/
def toShapeCode (code : RawShapeCode)
    (hsize : code.TablesWellSized) : ShapeCode where
  flagCount := code.flagCount
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach := decodedAttachment code hsize
  pairing :=
    Encoding.Table.boundedEntry code.pairing hsize.pairingTable.1
      hsize.pairingTable.2
  arity :=
    Encoding.Table.entry code.arity hsize.vertexTables.1
  portFlag := fun vertex =>
    let row :=
      Encoding.Table.entry code.portFlag hsize.vertexTables.2 vertex
    let hrow := selectedPortRow_spec code hsize vertex
    fun port =>
      Encoding.Table.boundedEntry row hrow.1 hrow.2 port
  boundaryFlag :=
    Encoding.Table.boundedEntry code.boundaryFlag hsize.boundaryTable.1
      hsize.boundaryTable.2
  circles := code.circles

/-- The first-stage dependent conversion is a left inverse to raw
serialisation of typed shapes. -/
theorem toShapeCode_ofShapeCode (code : ShapeCode)
    (hsize : (ofShapeCode code).TablesWellSized) :
    (ofShapeCode code).toShapeCode hsize = code := by
  cases code with
  | mk flagCount vertexCount boundaryCount attach pairing arity
      portFlag boundaryFlag circles =>
    unfold toShapeCode
    congr 1
    · funext index
      exact decodedAttachment_ofShapeCode _ hsize index
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.boundedEntry_ofFn_finVal_comp pairing _ _ index)
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.entry_ofFn arity _ index)
    · simp only [ofShapeCode, Encoding.Table.entry_ofFn]
      apply Function.hfunext rfl
      intro vertex otherVertex hvertex
      have hvertices : vertex = otherVertex := eq_of_heq hvertex
      subst otherVertex
      apply
        (Fin.heq_fun_iff (by simp [Encoding.Table.entry])).2
      intro port
      apply Fin.ext
      simp [Encoding.Table.boundedEntry, Encoding.Table.entry]
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.boundedEntry_ofFn_finVal_comp boundaryFlag _ _ index)

/-- Re-serialising a raw shape after its first-stage dependent conversion
recovers the original tables exactly.  Thus `TablesWellSized` is not merely
a soundness check: it characterises the raw tables represented by a
dependent `ShapeCode`. -/
theorem ofShapeCode_toShapeCode (code : RawShapeCode)
    (hsize : code.TablesWellSized) :
    ofShapeCode (code.toShapeCode hsize) = code := by
  unfold toShapeCode ofShapeCode
  congr 1
  · rw [List.map_ofFn]
    calc
      List.ofFn (attachmentCode ∘
          code.decodedAttachment hsize) =
          List.ofFn
            (Encoding.Table.entry code.attach
              hsize.attachLength) := by
            congr 1
            funext flag
            exact code.attachmentCode_decodedAttachment hsize flag
      _ = code.attach :=
        Encoding.Table.ofFn_entry code.attach hsize.attachLength
  · exact
      Encoding.Table.map_ofFn_boundedEntry_finVal
        code.pairing hsize.pairingTable.1 hsize.pairingTable.2
  · exact
      Encoding.Table.ofFn_entry code.arity
        hsize.vertexTables.1
  · calc
      (List.ofFn fun vertex =>
          (List.ofFn
              ((code.toShapeCode hsize).portFlag vertex)).map
            Fin.val) =
          List.ofFn
            (Encoding.Table.entry code.portFlag
              hsize.vertexTables.2) := by
            congr 1
            funext vertex
            exact
              Encoding.Table.map_ofFn_boundedEntry_finVal
                (Encoding.Table.entry code.portFlag
                  hsize.vertexTables.2 vertex)
                (code.selectedPortRow_spec hsize vertex).1
                (code.selectedPortRow_spec hsize vertex).2
      _ = code.portFlag :=
        Encoding.Table.ofFn_entry code.portFlag
          hsize.vertexTables.2
  · exact
      Encoding.Table.map_ofFn_boundedEntry_finVal
        code.boundaryFlag hsize.boundaryTable.1
          hsize.boundaryTable.2

/-- First-stage conversion respects equality of raw tables, independently
of the bound proofs supplied on the two sides. -/
theorem toShapeCode_congr
    {first second : RawShapeCode}
    (hcode : first = second)
    (hfirst : first.TablesWellSized)
    (hsecond : second.TablesWellSized) :
    first.toShapeCode hfirst =
      second.toShapeCode hsecond := by
  subst second
  have hproof : hfirst = hsecond := Subsingleton.elim _ _
  subst hsecond
  rfl

/-- A numeric shape bundled with all structural invariants required for
semantic denotation. -/
abbrev CheckedShapeCode :=
  {code : ShapeCode // code.WellFormed}

/-- Parse raw tables into a well-formed dependent shape.

Malformed lengths or bounds fail in the first branch; malformed pairing,
attachment, or completeness data fail in the second branch. -/
def parse (code : RawShapeCode) : Option CheckedShapeCode :=
  if hsize : code.TablesWellSized then
    let candidate := code.toShapeCode hsize
    if hwellFormed : candidate.WellFormed then
      some ⟨candidate, hwellFormed⟩
    else
      none
  else
    none

/-- Parsing succeeds exactly when the two validation stages have witnesses. -/
theorem parse_isSome_iff (code : RawShapeCode) :
    code.parse.isSome ↔
      ∃ hsize : code.TablesWellSized,
        (code.toShapeCode hsize).WellFormed := by
  unfold parse
  split
  · rename_i hsize
    dsimp only
    by_cases hwellFormed :
        (code.toShapeCode hsize).WellFormed
    · rw [dite_eq_left hwellFormed]
      simp only [Option.isSome_some, true_iff]
      exact ⟨hsize, hwellFormed⟩
    · rw [dite_eq_right hwellFormed]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨otherSize, hotherWellFormed⟩
      have hsizes : otherSize = hsize := Subsingleton.elim _ _
      subst otherSize
      exact hwellFormed hotherWellFormed
  · rename_i hnotSized
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hsize, _⟩
    exact hnotSized hsize

/-- A well-formed typed shape round-trips through raw serialisation and the
full two-stage parser. -/
theorem parse_ofShapeCode (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (ofShapeCode code).parse = some ⟨code, hwellFormed⟩ := by
  unfold parse
  split
  · rename_i hsize
    dsimp only
    split
    · rename_i hparsedWellFormed
      apply congrArg some
      apply Subtype.ext
      exact toShapeCode_ofShapeCode code hsize
    · rename_i hnotWellFormed
      exfalso
      apply hnotWellFormed
      rw [toShapeCode_ofShapeCode code hsize]
      exact hwellFormed
  · rename_i hnotSized
    exact (hnotSized (ofShapeCode_tablesWellSized code)).elim

end Undec.Core.Holant.Diagram.RawShapeCode
