module

public import Undec.Core.Holant.Bridge.ChallengeClosedSize
public import Undec.Core.Holant.Bridge.ChallengeClosedEvaluation
public import Undec.Core.Holant.Diagram.CodeLabelledEncoding
public import Undec.Core.Holant.Statement.RawCodeEncoding

/-!
# A labelled numeric code for a planar bipartite input

The direct closed shape carries one side tag and one source signature label
per vertex. Both are finite tables in a decodable bit encoding. The palette
is fixed outside the input, so a valid label's bit width has a constant
bound depending only on that palette.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Each concatenated vertex retains the statement's bipartition tag and
signature label. -/
def closedVertexLabel (code : RawCode) :
    Fin (code.left.length + code.right.length) → Bool × ℕ :=
  Fin.addCases
    (fun vertex => (false, (code.left.get vertex).label))
    (fun vertex => (true, (code.right.get vertex).label))

@[simp] theorem closedVertexLabel_left (code : RawCode)
    (vertex : Fin code.left.length) :
    closedVertexLabel code (Fin.castAdd code.right.length vertex) =
      (false, (code.left.get vertex).label) := by
  simp [closedVertexLabel]

@[simp] theorem closedVertexLabel_right (code : RawCode)
    (vertex : Fin code.right.length) :
    closedVertexLabel code (Fin.natAdd code.left.length vertex) =
      (true, (code.right.get vertex).label) := by
  simp [closedVertexLabel]

/-- The shape together with an explicit source-palette label at every
vertex, including isolated nullary vertices. -/
def closedLabelledCode (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    LabelledCode (fun _arity => Bool × ℕ) where
  shape := closedShape code hleft hright
  signatureCode := closedVertexLabel code

/-- Fixed encoding for one bipartition tag and one natural-number palette
label. -/
def closedVertexLabelEncoding (_arity : ℕ) :
    BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding

/-- The complete labelled numeric code uses the generic decodable shape
and dependent label-table encodings. -/
def closedLabelledBitEncoding :
    BitEncoding (LabelledCode (fun _arity => Bool × ℕ)) :=
  LabelledCode.bitEncoding closedVertexLabelEncoding

/-- The executable closed labelled code associated to a certified planar
input. Its erased validity proof supplies the finite incidence bijections. -/
def closedLabelledPlaneInput {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) :
    LabelledCode (fun _arity => Bool × ℕ) :=
  closedLabelledCode input.val input.property.1.2.2.1
    input.property.1.2.2.2

/-- Serialized numeric code produced from a certified planar input. -/
def encodeClosedPlaneInput {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) : List Bool :=
  closedLabelledBitEncoding.encode (closedLabelledPlaneInput P input)

theorem decode_encodeClosedPlaneInput {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    closedLabelledBitEncoding.decode (encodeClosedPlaneInput P input) =
      some (closedLabelledPlaneInput P input) := by
  exact closedLabelledBitEncoding.decode_encode _

/-- Decode a palette side and label as a vertex tensor. The input order is
reversed to match the direct shape's reversed physical port table. Invalid
labels or arities have zero weight, as in `rowValue`. -/
def closedPaletteSignature {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (arity : ℕ) (label : Bool × ℕ) :
    Signature K d arity :=
  fun input =>
    let side := if label.1 then palette.right else palette.left
    if hlabel : label.2 < side.length then
      let sig := side.get ⟨label.2, hlabel⟩
      if harity : arity = sig.arity then
        sig.table (fun port => input (Fin.rev (Fin.cast harity.symm port)))
      else 0
    else 0

@[simp] theorem closedPaletteSignature_left_row
    {K : Type} [Zero K] {d e : ℕ}
    (palette : Palette K d) (row : Row e)
    (input : Fin row.ports.length → Fin d) :
    closedPaletteSignature palette row.ports.length
        (false, row.label) input =
      rowSignature palette.left row (fun port => input (Fin.rev port)) := by
  rfl

@[simp] theorem closedPaletteSignature_right_row
    {K : Type} [Zero K] {d e : ℕ}
    (palette : Palette K d) (row : Row e)
    (input : Fin row.ports.length → Fin d) :
    closedPaletteSignature palette row.ports.length
        (true, row.label) input =
      rowSignature palette.right row (fun port => input (Fin.rev port)) := by
  rfl

private theorem closedPaletteSignature_left_cast
    {K : Type} [Zero K] {d e target : ℕ}
    (palette : Palette K d) (row : Row e)
    (hcount : row.ports.length = target)
    (input : Fin target → Fin d) :
    closedPaletteSignature palette target (false, row.label) input =
      rowSignature palette.left row
        (fun port => input (Fin.cast hcount (Fin.rev port))) := by
  cases hcount
  exact closedPaletteSignature_left_row palette row input

private theorem closedPaletteSignature_right_cast
    {K : Type} [Zero K] {d e target : ℕ}
    (palette : Palette K d) (row : Row e)
    (hcount : row.ports.length = target)
    (input : Fin target → Fin d) :
    closedPaletteSignature palette target (true, row.label) input =
      rowSignature palette.right row
        (fun port => input (Fin.cast hcount (Fin.rev port))) := by
  cases hcount
  exact closedPaletteSignature_right_row palette row input

/-- Decoding a labelled left vertex gives precisely the tensor installed
in the direct closed diagram. -/
theorem closedLabelled_signature_left
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.left.length) :
    closedPaletteSignature palette
        ((closedLabelledCode code hleft hright).shape.arity
          (Fin.castAdd code.right.length vertex))
        ((closedLabelledCode code hleft hright).signatureCode
          (Fin.castAdd code.right.length vertex)) =
      closedVertexSignature palette code
        (Fin.castAdd code.right.length vertex) := by
  funext input
  let hcount : (code.left.get vertex).ports.length =
      closedVertexArity code
        (Fin.castAdd code.right.length vertex) := by
    simp [closedVertexArity, List.get_eq_getElem]
  have h := closedPaletteSignature_left_cast palette
    (code.left.get vertex) hcount input
  simpa only [closedLabelledCode, closedShape,
    ShapeCode.closedMatching, closedVertexLabel_left,
    closedVertexSignature, Fin.addCases_left] using h

/-- The analogous decoder identity on right vertices. -/
theorem closedLabelled_signature_right
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.right.length) :
    closedPaletteSignature palette
        ((closedLabelledCode code hleft hright).shape.arity
          (Fin.natAdd code.left.length vertex))
        ((closedLabelledCode code hleft hright).signatureCode
          (Fin.natAdd code.left.length vertex)) =
      closedVertexSignature palette code
        (Fin.natAdd code.left.length vertex) := by
  funext input
  let hcount : (code.right.get vertex).ports.length =
      closedVertexArity code
        (Fin.natAdd code.left.length vertex) := by
    simp [closedVertexArity, List.get_eq_getElem]
  have h := closedPaletteSignature_right_cast palette
    (code.right.get vertex) hcount input
  simpa only [closedLabelledCode, closedShape,
    ShapeCode.closedMatching, closedVertexLabel_right,
    closedVertexSignature, Fin.addCases_right] using h

/-- The palette decoder agrees with the direct row tensor at every numeric
vertex, including nullary vertices. -/
theorem closedLabelled_signature_eq
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (fun vertex : Fin (code.left.length + code.right.length) =>
      closedPaletteSignature palette
        ((closedLabelledCode code hleft hright).shape.arity vertex)
        ((closedLabelledCode code hleft hright).signatureCode vertex)) =
      closedVertexSignature palette code := by
  funext vertex
  let join : Fin code.left.length ⊕ Fin code.right.length ≃
      Fin (code.left.length + code.right.length) := finSumFinEquiv
  have hreconstruct : join (join.symm vertex) = vertex :=
    join.apply_symm_apply vertex
  cases hcase : join.symm vertex with
  | inl leftVertex =>
      have hv : vertex = Fin.castAdd code.right.length leftVertex := by
        calc
          vertex = join (join.symm vertex) := hreconstruct.symm
          _ = join (Sum.inl leftVertex) := by rw [hcase]
          _ = _ := rfl
      subst vertex
      exact closedLabelled_signature_left
        palette code hleft hright leftVertex
  | inr rightVertex =>
      have hv : vertex = Fin.natAdd code.left.length rightVertex := by
        calc
          vertex = join (join.symm vertex) := hreconstruct.symm
          _ = join (Sum.inr rightVertex) := by rw [hcase]
          _ = _ := rfl
      subst vertex
      exact closedLabelled_signature_right
        palette code hleft hright rightVertex

/-- Decoding the labelled numeric code under the fixed palette produces
exactly the previously verified direct closed diagram. -/
theorem closedLabelled_denote_eq_closedDiagram
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedLabelledCode code hleft hright).denote
        (closedShape_wellFormed code hleft hright)
        (closedPaletteSignature palette) =
      closedDiagram palette code hleft hright := by
  unfold LabelledCode.denote closedDiagram
  congr 1
  exact closedLabelled_signature_eq palette code hleft hright

/-- The decodable labelled code has exactly the statement's Holant value. -/
theorem closedLabelled_evaluate_eq_holant
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    ((closedLabelledCode code hleft hright).denote
        (closedShape_wellFormed code hleft hright)
        (closedPaletteSignature palette)).evaluate Fin.elim0 =
      holant palette code := by
  rw [closedLabelled_denote_eq_closedDiagram]
  exact closedDiagram_evaluate_eq_holant palette code hleft hright

theorem closedLabelledPlaneInput_wellFormed {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (closedLabelledPlaneInput P input).shape.WellFormed :=
  closedShape_wellFormed input.val input.property.1.2.2.1
    input.property.1.2.2.2

theorem closedLabelledPlaneInput_planar {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (Source.canonicalMap (closedLabelledPlaneInput P input).shape
      (closedLabelledPlaneInput_wellFormed P input)).IsPlanar := by
  exact (isPlane_iff_closedShape_canonicalMapIsPlanar
    P.palette input.val input.property.1).mp input.property.2

theorem closedLabelledPlaneInput_evaluate {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    ((closedLabelledPlaneInput P input).denote
      (closedLabelledPlaneInput_wellFormed P input)
      (closedPaletteSignature P.palette)).evaluate Fin.elim0 =
      holant P.palette input.val := by
  exact closedLabelled_evaluate_eq_holant P.palette input.val
    input.property.1.2.2.1 input.property.1.2.2.2

private theorem closedVertexLabelEncoding_size_le_of_lt
    (arity : ℕ) (side : Bool) (label bound : ℕ)
    (hlabel : label < bound) :
    (closedVertexLabelEncoding arity).size (side, label) ≤
      bound + 3 := by
  rw [closedVertexLabelEncoding, prodBitEncoding_size]
  simp only [boolBitEncoding_size]
  have hsize := natSize_le_self label
  rw [natBitEncoding_size_eq_natSize]
  omega

/-- On a valid code, each vertex's tag-and-label encoding has a fixed
palette-dependent bit bound. -/
theorem closedVertexLabel_size_le_palette
    {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hwell : code.WellFormed palette)
    (vertex : Fin (code.left.length + code.right.length))
    (arity : ℕ) :
    (closedVertexLabelEncoding arity).size
        (closedVertexLabel code vertex) ≤
      palette.left.length + palette.right.length + 6 := by
  let join : Fin code.left.length ⊕ Fin code.right.length ≃
      Fin (code.left.length + code.right.length) := finSumFinEquiv
  have hreconstruct : join (join.symm vertex) = vertex :=
    join.apply_symm_apply vertex
  cases hcase : join.symm vertex with
  | inl leftVertex =>
      have hv : vertex = Fin.castAdd code.right.length leftVertex := by
        calc
          vertex = join (join.symm vertex) := hreconstruct.symm
          _ = join (Sum.inl leftVertex) := by rw [hcase]
          _ = _ := rfl
      subst vertex
      obtain ⟨hlabel, _⟩ := hwell.1
        (code.left.get leftVertex) (List.get_mem code.left leftVertex)
      rw [closedVertexLabel_left]
      have hbits := closedVertexLabelEncoding_size_le_of_lt
        arity false (code.left.get leftVertex).label
        palette.left.length hlabel
      omega
  | inr rightVertex =>
      have hv : vertex = Fin.natAdd code.left.length rightVertex := by
        calc
          vertex = join (join.symm vertex) := hreconstruct.symm
          _ = join (Sum.inr rightVertex) := by rw [hcase]
          _ = _ := rfl
      subst vertex
      obtain ⟨hlabel, _⟩ := hwell.2.1
        (code.right.get rightVertex) (List.get_mem code.right rightVertex)
      rw [closedVertexLabel_right]
      have hbits := closedVertexLabelEncoding_size_le_of_lt
        arity true (code.right.get rightVertex).label
        palette.right.length hlabel
      omega

/-- For each fixed palette, the complete decodable labelled code has a
polynomial bit bound in the statement input length. The palette-dependent
factor covers vertex labels; the cubic term covers shape tables. -/
theorem closedLabelledBitEncoding_size_le_inputLength
    {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hwell : code.WellFormed palette) :
    closedLabelledBitEncoding.size
        (closedLabelledCode code hwell.2.2.1 hwell.2.2.2) ≤
      2000 * (5 * (encodeRawCode code).length + 1) ^ 3 + 1 +
        2 * ((encodeRawCode code).length *
          (palette.left.length + palette.right.length + 7) + 1) := by
  let labelBound := palette.left.length + palette.right.length + 6
  have hlabels :
      (finitePiBitEncoding
          (fun vertex : Fin (code.left.length + code.right.length) =>
            closedVertexLabelEncoding
              (closedVertexArity code vertex))).size
          (closedVertexLabel code) ≤
        2 * ((code.left.length + code.right.length) *
          (labelBound + 1) + 1) := by
    exact finitePiBitEncoding_size_le
      (fun vertex : Fin (code.left.length + code.right.length) =>
        closedVertexLabelEncoding (closedVertexArity code vertex))
      (closedVertexLabel code) labelBound
      (fun vertex =>
        closedVertexLabel_size_le_palette palette code hwell vertex _)
  have hshape := closedShape_bitEncoding_size_le_inputLength_cubic
    palette code hwell
  have hvertices := vertexRows_le_encodeRawCode_length code
  have hverticesMul :
      (code.left.length + code.right.length) * (labelBound + 1) ≤
        (encodeRawCode code).length * (labelBound + 1) :=
    Nat.mul_le_mul_right (labelBound + 1) hvertices
  rw [closedLabelledBitEncoding, LabelledCode.bitEncoding_size]
  change 2 * Diagram.ShapeCode.bitEncoding.size
      (closedShape code hwell.2.2.1 hwell.2.2.2) + 1 +
      (finitePiBitEncoding
        (fun vertex : Fin (code.left.length + code.right.length) =>
          closedVertexLabelEncoding
            (closedVertexArity code vertex))).size
          (closedVertexLabel code) ≤ _
  have hfactor : labelBound + 1 =
      palette.left.length + palette.right.length + 7 := by
    dsimp [labelBound]
  rw [hfactor] at hlabels hverticesMul
  omega

theorem encodeClosedPlaneInput_length_le {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (encodeClosedPlaneInput P input).length ≤
      2000 * (5 * (encodePlaneInput P input).length + 1) ^ 3 + 1 +
        2 * ((encodePlaneInput P input).length *
          (P.palette.left.length + P.palette.right.length + 7) + 1) := by
  change closedLabelledBitEncoding.size
      (closedLabelledCode input.val input.property.1.2.2.1
        input.property.1.2.2.2) ≤
    2000 * (5 * (encodeRawCode input.val).length + 1) ^ 3 + 1 +
      2 * ((encodeRawCode input.val).length *
        (P.palette.left.length + P.palette.right.length + 7) + 1)
  exact
    closedLabelledBitEncoding_size_le_inputLength
      P.palette input.val input.property.1

/-- The same output bound using the reusable Boolean raw-code encoding as
the input size measure. -/
theorem encodeClosedPlaneInput_length_le_rawBitEncoding
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (encodeClosedPlaneInput P input).length ≤
      2000 * (5 * rawCodeBitEncoding.size input.val + 1) ^ 3 + 1 +
        2 * (rawCodeBitEncoding.size input.val *
          (P.palette.left.length + P.palette.right.length + 7) + 1) := by
  have hsource := encodePlaneInput_length_le_rawCodeBitEncoding_size
    P input
  have hshape :
      (5 * (encodePlaneInput P input).length + 1) ^ 3 ≤
        (5 * rawCodeBitEncoding.size input.val + 1) ^ 3 := by
    apply Nat.pow_le_pow_left
    omega
  have hlabels :
      (encodePlaneInput P input).length *
          (P.palette.left.length + P.palette.right.length + 7) ≤
        rawCodeBitEncoding.size input.val *
          (P.palette.left.length + P.palette.right.length + 7) :=
    Nat.mul_le_mul_right _ hsource
  have hlength := encodeClosedPlaneInput_length_le P input
  omega

/-- Every certified planar input has a decodable, planar, value-preserving
numeric labelled code with a fixed-palette polynomial bit bound. This is a
representation theorem; a TM2 constructor certificate is separate. -/
theorem exists_short_planar_labelledCode
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    ∃ coded : LabelledCode (fun _arity => Bool × ℕ),
      ∃ hboundary : coded.shape.boundaryCount = 0,
      ∃ hshape : coded.shape.WellFormed,
        (Source.canonicalMap coded.shape hshape).IsPlanar ∧
        (coded.denote hshape
          (closedPaletteSignature P.palette)).evaluate
            (fun boundary => Fin.elim0 (Fin.cast hboundary boundary)) =
            holant P.palette input.val ∧
        closedLabelledBitEncoding.size coded ≤
          2000 * (5 * (encodePlaneInput P input).length + 1) ^ 3 + 1 +
            2 * ((encodePlaneInput P input).length *
              (P.palette.left.length + P.palette.right.length + 7) + 1) := by
  let code := input.val
  let hwell := input.property.1
  let hleft := hwell.2.2.1
  let hright := hwell.2.2.2
  refine ⟨closedLabelledPlaneInput P input,
    rfl, closedShape_wellFormed code hleft hright, ?_, ?_, ?_⟩
  · exact (isPlane_iff_closedShape_canonicalMapIsPlanar
      P.palette code hwell).mp input.property.2
  · convert closedLabelled_evaluate_eq_holant
      P.palette code hleft hright using 1
    congr 1
  · simpa only [closedLabelledPlaneInput, encodePlaneInput_length] using
      closedLabelledBitEncoding_size_le_inputLength
        P.palette code hwell

end Undec.Core.Holant.Bridge
