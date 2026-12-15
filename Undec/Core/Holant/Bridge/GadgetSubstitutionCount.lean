module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionSemantics

/-!
# Tracking adjoined labels through gadget substitution

The physical insertion machine deletes the selected host label and appends
the gadget's labels. This file exposes that exact list equation for the
side-and-index labels used by planar bipartite Holant. It is the bookkeeping
needed to iterate one-vertex substitution over every adjoined occurrence.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- The framed side-and-index label words in canonical vertex order. -/
def encodedPaletteLabels
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (List Bool) :=
  List.ofFn
    (LabelledCode.codeWords closedVertexLabelEncoding code).signatureCode

@[simp]
theorem encodedPaletteLabels_length
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (encodedPaletteLabels code).length = code.shape.vertexCount := by
  simp [encodedPaletteLabels, LabelledCode.codeWords]

@[simp]
theorem encodedPaletteLabels_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : Fin code.shape.vertexCount) :
    (encodedPaletteLabels code).get
        ⟨vertex.val, by simp⟩ =
      (closedVertexLabelEncoding (code.shape.arity vertex)).encode
        (code.signatureCode vertex) := by
  simp [encodedPaletteLabels, LabelledCode.codeWords]

/-- A side-and-index label lies beyond the original palette's list. -/
def IsForeignLabel
    {K : Type} {d : ℕ}
    (palette : Palette K d) (label : Bool × ℕ) : Prop :=
  (paletteSide palette label.1).length ≤ label.2

instance instDecidableIsForeignLabel
    {K : Type} {d : ℕ}
    (palette : Palette K d) (label : Bool × ℕ) :
    Decidable (IsForeignLabel palette label) := by
  unfold IsForeignLabel
  infer_instance

/-- Decode an encoded palette label before testing whether it lies beyond
the base palette. Invalid words are not counted as foreign; code-produced
label words always decode successfully. -/
def IsForeignWord
    {K : Type} {d : ℕ}
    (palette : Palette K d) (word : List Bool) : Prop :=
  match (closedVertexLabelEncoding 0).decode word with
  | some label => IsForeignLabel palette label
  | none => False

instance instDecidableIsForeignWord
    {K : Type} {d : ℕ}
    (palette : Palette K d) (word : List Bool) :
    Decidable (IsForeignWord palette word) := by
  unfold IsForeignWord
  split <;> infer_instance

@[simp]
theorem isForeignWord_encode
    {K : Type} {d arity : ℕ}
    (palette : Palette K d) (label : Bool × ℕ) :
    IsForeignWord palette
        ((closedVertexLabelEncoding arity).encode label) ↔
      IsForeignLabel palette label := by
  change (match
      (closedVertexLabelEncoding arity).decode
        ((closedVertexLabelEncoding arity).encode label) with
    | some decoded => IsForeignLabel palette decoded
    | none => False) ↔ _
  rw [(closedVertexLabelEncoding arity).decode_encode]

/-- An extended-palette label that is numerically in the old range has
the same signature and arity as its old-palette entry. -/
theorem PaletteLabelValid.of_extend_of_notForeign
    {K : Type} {d arity : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend newLeft newRight) arity label)
    (hnotForeign : ¬IsForeignLabel palette label) :
    PaletteLabelValid palette arity label := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  cases side with
  | false =>
      change Fin (palette.left ++ newLeft).length at index
      change index.val = number at hindex
      have hbase : number < palette.left.length := by
        simpa [IsForeignLabel, paletteSide] using
          Nat.lt_of_not_ge hnotForeign
      subst number
      refine ⟨⟨index.val, hbase⟩, rfl, ?_⟩
      have hget :
          (palette.left ++ newLeft)[index.val] =
            palette.left[index.val] :=
        List.getElem_append_left hbase
      have harity' :
          (palette.left ++ newLeft)[index.val].arity = arity := by
        simpa [Palette.extend, paletteSide,
          List.get_eq_getElem] using harity
      simpa [paletteSide, List.get_eq_getElem, hget]
        using harity'
  | true =>
      change Fin (palette.right ++ newRight).length at index
      change index.val = number at hindex
      have hbase : number < palette.right.length := by
        simpa [IsForeignLabel, paletteSide] using
          Nat.lt_of_not_ge hnotForeign
      subst number
      refine ⟨⟨index.val, hbase⟩, rfl, ?_⟩
      have hget :
          (palette.right ++ newRight)[index.val] =
            palette.right[index.val] :=
        List.getElem_append_left hbase
      have harity' :
          (palette.right ++ newRight)[index.val].arity = arity := by
        simpa [Palette.extend, paletteSide,
          List.get_eq_getElem] using harity
      simpa [paletteSide, List.get_eq_getElem, hget]
        using harity'

/-- The number of actual vertices whose numeric side-and-index label is
outside the base palette. -/
def foreignVertexCount
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  (encodedPaletteLabels code).countP (IsForeignWord palette)

/-- The physical encoded label list after dependent insertion is the
host list with one selected entry erased, followed by the gadget list. -/
theorem encodedLabels_insertOrientedDependent
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    List.ofFn
        (LabelledCode.codeWords closedVertexLabelEncoding
          (LabelledCode.insertOrientedDependent input)).signatureCode =
      (List.ofFn
        (LabelledCode.codeWords closedVertexLabelEncoding
          input.host).signatureCode).eraseIdx input.removed.val ++
        List.ofFn
          (LabelledCode.codeWords closedVertexLabelEncoding
            input.gadget).signatureCode := by
  have hwords := LabelledCode.codeWords_insertOrientedDependent
    closedVertexLabelEncoding input
  have hflat := congrArg Prod.snd
    (LabelledCode.flat_insertOrientedConstant
      (input.codeWords closedVertexLabelEncoding))
  rw [hwords]
  simpa only [LabelledCode.flat,
    LabelledCode.ValidOrientedInsertionInputDependent.codeWords]
    using hflat

theorem encodedPaletteLabels_insertOrientedDependent
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    encodedPaletteLabels
        (LabelledCode.insertOrientedDependent input) =
      (encodedPaletteLabels input.host).eraseIdx
          input.removed.val ++
        encodedPaletteLabels input.gadget :=
  encodedLabels_insertOrientedDependent input

/-- Erasing one selected entry removes exactly its contribution to a
predicate count. -/
theorem list_countP_eraseIdx_add
    {α : Type} (predicate : α → Prop)
    [DecidablePred predicate]
    (values : List α) (index : Fin values.length) :
    values.countP predicate =
      (values.eraseIdx index.val).countP predicate +
        if predicate (values.get index) then 1 else 0 := by
  induction values with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
      cases index using Fin.cases with
      | zero =>
          simp [List.countP_cons]
          rfl
      | succ rest =>
          simpa [List.countP_cons, List.eraseIdx,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using ih rest

/-- A selected host label's predicate contribution is removed exactly
once; every gadget label is appended. This equation is independent of
the choice of predicate on encoded label words. -/
theorem encodedLabelCount_insertOrientedDependent
    (predicate : List Bool → Prop)
    [DecidablePred predicate]
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    (encodedPaletteLabels
        (LabelledCode.insertOrientedDependent input)).countP
          predicate +
      (if predicate
          ((encodedPaletteLabels input.host).get
            ⟨input.removed.val, by simp⟩) then 1 else 0) =
        (encodedPaletteLabels input.host).countP predicate +
          (encodedPaletteLabels input.gadget).countP predicate := by
  rw [encodedPaletteLabels_insertOrientedDependent,
    List.countP_append]
  have hremove := list_countP_eraseIdx_add
    predicate (encodedPaletteLabels input.host)
      ⟨input.removed.val, by simp⟩
  simp only at hremove
  omega

/-- Insertion removes one foreign label exactly when the selected host
vertex is foreign, and adds exactly the foreign labels present in the
replacement gadget. -/
theorem foreignVertexCount_insertOrientedDependent
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    foreignVertexCount palette
        (LabelledCode.insertOrientedDependent input) +
      (if IsForeignLabel palette
          (input.host.signatureCode input.removed) then 1 else 0) =
        foreignVertexCount palette input.host +
          foreignVertexCount palette input.gadget := by
  have hcount := encodedLabelCount_insertOrientedDependent
    (IsForeignWord palette) input
  simpa only [foreignVertexCount, encodedPaletteLabels_get,
    isForeignWord_encode] using hcount

/-- A gadget whose every vertex has a valid base-palette label contributes
no foreign labels to any substitution. -/
theorem foreignVertexCount_eq_zero_of_supported
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code) :
    foreignVertexCount palette code = 0 := by
  unfold foreignVertexCount encodedPaletteLabels
  apply List.countP_eq_zero.mpr
  intro word hword
  obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hword
  subst word
  obtain ⟨index, hindex, _⟩ := hsupported vertex
  intro hforeign
  have hwordForeign : IsForeignWord palette
      ((closedVertexLabelEncoding
        (code.shape.arity vertex)).encode
          (code.signatureCode vertex)) := by
    exact of_decide_eq_true hforeign
  have hforeign' := (isForeignWord_encode palette
    (code.signatureCode vertex)).mp hwordForeign
  have hbound :
      (code.signatureCode vertex).2 <
        (paletteSide palette
          (code.signatureCode vertex).1).length := by
    rw [← hindex]
    exact index.isLt
  exact Nat.not_le_of_gt hbound hforeign'

/-- Once all foreign labels have been eliminated, an extended-palette
code is supported by the original palette. -/
theorem PaletteSupported.of_extend_of_foreignVertexCount_zero
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hextended : PaletteSupported
      (palette.extend newLeft newRight) code)
    (hzero : foreignVertexCount palette code = 0) :
    PaletteSupported palette code := by
  intro vertex
  have hnone := List.countP_eq_zero.mp
    (show (encodedPaletteLabels code).countP
      (IsForeignWord palette) = 0 from hzero)
  have hmem :
      (closedVertexLabelEncoding
        (code.shape.arity vertex)).encode
          (code.signatureCode vertex) ∈
        encodedPaletteLabels code := by
    unfold encodedPaletteLabels
    apply List.mem_ofFn.mpr
    exact ⟨vertex, rfl⟩
  have hnotForeign :
      ¬IsForeignLabel palette
        (code.signatureCode vertex) := by
    intro hforeign
    have hwordForeign : IsForeignWord palette
        ((closedVertexLabelEncoding
          (code.shape.arity vertex)).encode
            (code.signatureCode vertex)) :=
      (isForeignWord_encode palette
        (code.signatureCode vertex)).mpr hforeign
    exact hnone _ hmem (by simpa using hwordForeign)
  exact PaletteLabelValid.of_extend_of_notForeign
    palette newLeft newRight _ (hextended vertex)
      hnotForeign

theorem PaletteSupported.foreignVertexCount_zero_iff
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hextended : PaletteSupported
      (palette.extend newLeft newRight) code) :
    foreignVertexCount palette code = 0 ↔
      PaletteSupported palette code := by
  constructor
  · exact PaletteSupported.of_extend_of_foreignVertexCount_zero
      palette newLeft newRight code hextended
  · exact foreignVertexCount_eq_zero_of_supported
      palette code

/-- A positive foreign-label count identifies a physical host vertex
with an adjoined numeric label. -/
theorem exists_foreign_vertex_of_count_pos
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hpositive : 0 < foreignVertexCount palette code) :
    ∃ vertex : Fin code.shape.vertexCount,
      IsForeignLabel palette
        (code.signatureCode vertex) := by
  by_contra hnone
  have hnone' : ∀ vertex : Fin code.shape.vertexCount,
      ¬IsForeignLabel palette
        (code.signatureCode vertex) := by
    simpa only [not_exists] using hnone
  have hzero : foreignVertexCount palette code = 0 := by
    unfold foreignVertexCount encodedPaletteLabels
    apply List.countP_eq_zero.mpr
    intro word hword hforeign
    obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hword
    subst word
    have hwordForeign : IsForeignWord palette
        ((closedVertexLabelEncoding
          (code.shape.arity vertex)).encode
            (code.signatureCode vertex)) := by
      exact of_decide_eq_true hforeign
    exact hnone' vertex
      ((isForeignWord_encode palette
        (code.signatureCode vertex)).mp hwordForeign)
  omega

/-- Every physically present foreign vertex contributes to the count. -/
theorem foreignVertexCount_pos_of_foreign
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : Fin code.shape.vertexCount)
    (hforeign : IsForeignLabel palette
      (code.signatureCode vertex)) :
    0 < foreignVertexCount palette code := by
  by_contra hnot
  have hzero : foreignVertexCount palette code = 0 :=
    Nat.eq_zero_of_not_pos hnot
  unfold foreignVertexCount at hzero
  have hnone := List.countP_eq_zero.mp hzero
  have hmem :
      (closedVertexLabelEncoding
        (code.shape.arity vertex)).encode
          (code.signatureCode vertex) ∈ encodedPaletteLabels code := by
    exact List.mem_ofFn.mpr ⟨vertex, rfl⟩
  exact (hnone _ hmem)
    (decide_eq_true
      ((isForeignWord_encode palette
        (code.signatureCode vertex)).mpr hforeign))

/-- Positivity is exactly the existence of a foreign physical label. -/
theorem foreignVertexCount_pos_iff_exists_foreign
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    0 < foreignVertexCount palette code ↔
      ∃ vertex : Fin code.shape.vertexCount,
        IsForeignLabel palette (code.signatureCode vertex) := by
  constructor
  · exact exists_foreign_vertex_of_count_pos palette code
  · rintro ⟨vertex, hforeign⟩
    exact foreignVertexCount_pos_of_foreign
      palette code vertex hforeign

/-- Replacing a selected foreign vertex by a source-palette gadget
strictly decreases the number of foreign labels. This well-founded
measure remains valid even when other adjoined labels are still present. -/
theorem foreignVertexCount_insert_lt
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hforeign : IsForeignLabel palette
      (input.host.signatureCode input.removed))
    (hgadget : PaletteSupported palette input.gadget) :
    foreignVertexCount palette
        (LabelledCode.insertOrientedDependent input) <
      foreignVertexCount palette input.host := by
  have hcount := foreignVertexCount_insertOrientedDependent
    palette input
  rw [foreignVertexCount_eq_zero_of_supported
    palette input.gadget hgadget] at hcount
  simp only [ite_eq_left hforeign, Nat.add_zero] at hcount
  omega

/-- A source-palette replacement removes exactly one foreign vertex,
including when other foreign vertices remain in the host. -/
theorem foreignVertexCount_insert_add_one
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hforeign : IsForeignLabel palette
      (input.host.signatureCode input.removed))
    (hgadget : PaletteSupported palette input.gadget) :
    foreignVertexCount palette
        (LabelledCode.insertOrientedDependent input) + 1 =
      foreignVertexCount palette input.host := by
  have hcount := foreignVertexCount_insertOrientedDependent
    palette input
  rw [foreignVertexCount_eq_zero_of_supported
    palette input.gadget hgadget] at hcount
  simpa only [ite_eq_left hforeign, Nat.add_zero] using hcount

end Undec.Core.Holant.Bridge
