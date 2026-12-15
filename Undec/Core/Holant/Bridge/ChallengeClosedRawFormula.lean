module

public import Undec.Core.Holant.Bridge.ChallengeClosedEvaluation
public import Undec.Core.Holant.Bridge.ChallengeClosedRawBackedSize
public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Diagram.CodeRawBackedEncoding

/-!
# Proof-free raw tables for the closed input diagram

The closed shape used by the semantic bridge is built from finite
equivalences.  These formulas expose the corresponding unchecked numeric
tables directly from a statement input.  They make the target of a future
bit-level constructor independent of incidence and planarity proofs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Search the ordered port table for the vertex carrying an edge.  The
default is relevant only for malformed input codes. -/
def sideVertexLookup {e : ℕ} (rows : List (Row e))
    (edge : Fin e) : ℕ :=
  (((rowPortCandidates rows).find? fun position =>
    decide (edgeAt rows position = edge)).map fun position =>
      position.1.val).getD 0

/-- On a unit-incidence side, the proof-free search agrees with the
computable inverse used by the closed shape. -/
theorem sideVertexLookup_eq_inverse {e : ℕ}
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (edge : Fin e) :
    sideVertexLookup rows edge =
      ((sidePortEquiv rows hcount).symm edge).1.val := by
  let candidates := rowPortCandidates rows
  let found := candidates.find? fun position =>
    decide (edgeAt rows position = edge)
  have hsome : found.isSome = true := by
    apply List.find?_isSome.mpr
    let position := (sidePortEquiv rows hcount).symm edge
    refine ⟨position, mem_rowPortCandidates rows position, ?_⟩
    have hposition : edgeAt rows position = edge :=
      (sidePortEquiv rows hcount).apply_symm_apply edge
    simp [hposition]
  cases hfound : found with
  | none => simp [hfound] at hsome
  | some position =>
      have hmatch : edgeAt rows position = edge := by
        have h := List.find?_some
          (p := fun position => decide (edgeAt rows position = edge))
          (l := candidates) hfound
        simpa using h
      have heq : position = (sidePortEquiv rows hcount).symm edge := by
        apply (edgeAt_bijective rows hcount).1
        have hinverse :
            edgeAt rows ((sidePortEquiv rows hcount).symm edge) = edge :=
          (sidePortEquiv rows hcount).apply_symm_apply edge
        exact hmatch.trans hinverse.symm
      change (found.map fun position => position.1.val).getD 0 = _
      rw [hfound]
      simp [heq]

/-- The two flags of edge `i` have consecutive ranks `2i` and `2i+1`.
This total numeric operation also gives a value on every malformed code. -/
def closedPartnerIndex (flag : ℕ) : ℕ :=
  if flag % 2 = 0 then flag + 1 else flag - 1

/-- Numeric vertex index and parity tag of the endpoint of a flag. -/
def closedAttachmentIndex (code : RawCode)
    (flag : Fin (code.edgeCount * 2)) : ℕ :=
  let edge : Fin code.edgeCount :=
    ⟨flag.val / 2, by omega⟩
  if flag.val % 2 = 0 then
    2 * sideVertexLookup code.left edge
  else
    2 * (code.left.length + sideVertexLookup code.right edge)

/-- Raw flag indices in physical port order.  Physical order is the
reverse of the statement's cyclic order. -/
def closedPortIndexRow {e : ℕ} (side : Bool) (row : Row e) : List ℕ :=
  List.ofFn fun port : Fin row.ports.length =>
    2 * (row.ports.get (Fin.rev port)).val + side.toNat

/-- Complete unchecked raw tables of the input's closed diagram.  All
fields are computed from the raw code without using validity proofs. -/
def closedRawShape (code : RawCode) : RawShapeCode where
  flagCount := code.edgeCount * 2
  vertexCount := code.left.length + code.right.length
  boundaryCount := 0
  attach := List.ofFn (closedAttachmentIndex code)
  pairing := List.ofFn fun flag : Fin (code.edgeCount * 2) =>
    closedPartnerIndex flag.val
  arity := code.left.map (fun row => row.ports.length) ++
    code.right.map (fun row => row.ports.length)
  portFlag := code.left.map (closedPortIndexRow false) ++
    code.right.map (closedPortIndexRow true)
  boundaryFlag := []
  circles := 0

/-- The left dart of an edge is attached to a left-row vertex. -/
theorem closedShape_attach_left_edge (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (edge : Fin code.edgeCount) :
    (closedShape code hleft hright).attach
        (dartEquiv code (edge, false)) =
      Sum.inl (Fin.castAdd code.right.length
        ((sidePortEquiv code.left hleft).symm edge).1) := by
  rcases hp : (sidePortEquiv code.left hleft).symm edge with
    ⟨vertex, port⟩
  have hedge : (code.left.get vertex).ports.get port = edge := by
    have h := (sidePortEquiv code.left hleft).apply_symm_apply edge
    change edgeAt code.left
      ((sidePortEquiv code.left hleft).symm edge) = edge at h
    rw [hp] at h
    exact h
  have hflag := closedPortFlagEquiv_left code hleft hright
    vertex (Fin.rev port)
  simp only [Fin.rev_rev, hedge] at hflag
  unfold closedShape ShapeCode.closedMatching
  rw [← hflag]
  simp

/-- The right dart of an edge is attached to a right-row vertex. -/
theorem closedShape_attach_right_edge (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (edge : Fin code.edgeCount) :
    (closedShape code hleft hright).attach
        (dartEquiv code (edge, true)) =
      Sum.inl (Fin.natAdd code.left.length
        ((sidePortEquiv code.right hright).symm edge).1) := by
  rcases hp : (sidePortEquiv code.right hright).symm edge with
    ⟨vertex, port⟩
  have hedge : (code.right.get vertex).ports.get port = edge := by
    have h := (sidePortEquiv code.right hright).apply_symm_apply edge
    change edgeAt code.right
      ((sidePortEquiv code.right hright).symm edge) = edge at h
    rw [hp] at h
    exact h
  have hflag := closedPortFlagEquiv_right code hleft hright
    vertex (Fin.rev port)
  simp only [Fin.rev_rev, hedge] at hflag
  unfold closedShape ShapeCode.closedMatching
  rw [← hflag]
  simp

/-- On unit-incidence inputs the proof-free tables are exactly the typed
closed shape's raw-backed representation. -/
theorem closedRawShape_eq_ofShapeCode (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    closedRawShape code =
      RawShapeCode.ofShapeCode (closedShape code hleft hright) := by
  unfold closedRawShape RawShapeCode.ofShapeCode
  congr 1
  case e_attach =>
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext flag
    obtain ⟨dart, rfl⟩ := (dartEquiv code).surjective flag
    rcases dart with ⟨edge, side⟩
    cases side with
    | false =>
        change closedAttachmentIndex code
            (dartEquiv code (edge, false)) =
          RawShapeCode.attachmentCode
            ((closedShape code hleft hright).attach
              (dartEquiv code (edge, false)))
        rw [closedShape_attach_left_edge]
        change closedAttachmentIndex code
            (dartEquiv code (edge, false)) =
          2 * ((sidePortEquiv code.left hleft).symm edge).1.val
        simp [closedAttachmentIndex, dartEquiv_rank, dartRank,
          Nat.mul_mod_right]
        exact sideVertexLookup_eq_inverse code.left hleft edge
    | true =>
        change closedAttachmentIndex code
            (dartEquiv code (edge, true)) =
          RawShapeCode.attachmentCode
            ((closedShape code hleft hright).attach
              (dartEquiv code (edge, true)))
        rw [closedShape_attach_right_edge]
        change closedAttachmentIndex code
            (dartEquiv code (edge, true)) =
          2 * (code.left.length +
            ((sidePortEquiv code.right hright).symm edge).1.val)
        simp [closedAttachmentIndex, dartEquiv_rank, dartRank]
        convert sideVertexLookup_eq_inverse code.right hright edge using 1
        congr 1
        apply Fin.ext
        dsimp
        omega
  case e_pairing =>
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext flag
    obtain ⟨dart, rfl⟩ := (dartEquiv code).surjective flag
    rcases dart with ⟨edge, side⟩
    change closedPartnerIndex (dartEquiv code (edge, side)).val =
      ((closedShape code hleft hright).pairing
        (dartEquiv code (edge, side))).val
    rw [closedShape_pairing_dart, dartEquiv_rank, dartEquiv_rank]
    cases side <;> simp [closedPartnerIndex, dartRank, flipDart]
  case e_arity =>
    change code.left.map (fun row => row.ports.length) ++
      code.right.map (fun row => row.ports.length) =
        List.ofFn (closedVertexArity code)
    calc
      _ = List.ofFn (Fin.append
          (fun vertex : Fin code.left.length =>
            (code.left.get vertex).ports.length)
          (fun vertex : Fin code.right.length =>
            (code.right.get vertex).ports.length)) := by
        rw [List.ofFn_fin_append]
        simp [List.ofFn_comp', Function.comp_def]
      _ = List.ofFn (closedVertexArity code) := by
        congr 1
  case e_portFlag =>
    simp only [List.map_ofFn]
    calc
      _ = List.ofFn (Fin.append
          (fun vertex : Fin code.left.length =>
            closedPortIndexRow false (code.left.get vertex))
          (fun vertex : Fin code.right.length =>
            closedPortIndexRow true (code.right.get vertex))) := by
        rw [List.ofFn_fin_append]
        simp
      _ = List.ofFn (fun vertex : Fin (code.left.length + code.right.length) =>
          List.ofFn (Fin.val ∘
            (closedShape code hleft hright).portFlag vertex)) := by
        congr 1
        funext vertex
        induction vertex using Fin.addCases with
        | left vertex =>
            simp only [Fin.append_left]
            unfold closedPortIndexRow
            simp only [closedShape, ShapeCode.closedMatching,
              closedVertexArity, Fin.addCases_left,
              List.get_eq_getElem]
            apply congrArg List.ofFn
            funext port
            have h := closedPortFlagEquiv_left code hleft hright
              vertex port
            have hrank := congrArg Fin.val h
            simp only [dartEquiv_rank, dartRank] at hrank
            exact hrank.symm
        | right vertex =>
            simp only [Fin.append_right]
            unfold closedPortIndexRow
            simp only [closedShape, ShapeCode.closedMatching,
              closedVertexArity, Fin.addCases_right,
              List.get_eq_getElem]
            apply congrArg List.ofFn
            funext port
            have h := closedPortFlagEquiv_right code hleft hright
              vertex port
            have hrank := congrArg Fin.val h
            simp only [dartEquiv_rank, dartRank, ite_true] at hrank
            exact hrank.symm

/-- The unchecked constructor passes the complete structural parser on
every unit-incidence input. -/
theorem closedRawShape_parse (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedRawShape code).parse =
      some ⟨closedShape code hleft hright,
        closedShape_wellFormed code hleft hright⟩ := by
  rw [closedRawShape_eq_ofShapeCode code hleft hright]
  exact RawShapeCode.parse_ofShapeCode _
    (closedShape_wellFormed code hleft hright)

/-- The proof-free raw constructor produces exactly the shape bytes in
the raw-backed encoding of the typed closed diagram. -/
theorem closedRawShape_encode_eq_closedShape_rawBacked
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    RawShapeCode.bitEncoding.encode (closedRawShape code) =
      ShapeCode.rawBackedBitEncoding.encode
        (closedShape code hleft hright) := by
  rw [closedRawShape_eq_ofShapeCode code hleft hright]
  rfl

/-- Bipartition tags and palette labels in the same vertex order as the
closed raw shape. -/
def closedRawLabelRows (code : RawCode) : List (Bool × ℕ) :=
  code.left.map (fun row => (false, row.label)) ++
    code.right.map (fun row => (true, row.label))

theorem closedRawLabelRows_eq_ofFn (code : RawCode) :
    closedRawLabelRows code = List.ofFn (closedVertexLabel code) := by
  unfold closedRawLabelRows
  calc
    _ = List.ofFn (Fin.append
        (fun vertex : Fin code.left.length =>
          (false, (code.left.get vertex).label))
        (fun vertex : Fin code.right.length =>
          (true, (code.right.get vertex).label))) := by
      rw [List.ofFn_fin_append]
      simp [List.ofFn_comp', Function.comp_def]
    _ = List.ofFn (closedVertexLabel code) := by
      congr 1

/-- A total proof-free output word for the complete labelled diagram.
The outer frame separates the raw shape bytes from the label row list. -/
def closedRawBackedLabelledWord (code : RawCode) : List Bool :=
  productFirstFrame
      (RawShapeCode.bitEncoding.encode (closedRawShape code)) ++
    (listBitEncoding bitstringEncoding).encode
      ((closedRawLabelRows code).map fun label =>
        (prodBitEncoding boolBitEncoding natBitEncoding).encode label)

/-- Product encoding for the two proof-free output fields. -/
def closedRawOutputFieldsEncoding :
    BitEncoding (RawShapeCode × List (Bool × ℕ)) :=
  prodBitEncoding RawShapeCode.bitEncoding
    (listBitEncoding
      (prodBitEncoding boolBitEncoding natBitEncoding))

/-- The complete raw-backed labelled word is already the ordinary product
encoding of the shape and label list. No custom framing step is needed once
both fields have machine witnesses. -/
theorem closedRawBackedLabelledWord_eq_product
    (code : RawCode) :
    closedRawBackedLabelledWord code =
      closedRawOutputFieldsEncoding.encode
        (closedRawShape code, closedRawLabelRows code) := by
  unfold closedRawBackedLabelledWord closedRawOutputFieldsEncoding
  rw [prodBitEncoding_encode]
  congr 1
  exact listBitEncoding_encode_map_of_encode_eq
    (prodBitEncoding boolBitEncoding natBitEncoding)
    bitstringEncoding
    (fun label =>
      (prodBitEncoding boolBitEncoding natBitEncoding).encode label)
    (fun _ => by rfl) (closedRawLabelRows code)

/-- On unit-incidence inputs the total word is exactly the raw-backed
encoding of the typed closed labelled diagram. -/
theorem closedRawBackedLabelledWord_eq (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    closedRawBackedLabelledWord code =
      closedLabelledRawBackedBitEncoding.encode
        (closedLabelledCode code hleft hright) := by
  unfold closedRawBackedLabelledWord
  rw [closedRawShape_eq_ofShapeCode code hleft hright]
  rw [closedRawLabelRows_eq_ofFn]
  rw [List.map_ofFn]
  rfl

/-- The formula also applies directly to a certified planar input, with
the same bytes as its raw-backed labelled-code encoder. -/
theorem closedRawBackedLabelledWord_planeInput
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    closedRawBackedLabelledWord input.val =
      closedLabelledRawBackedBitEncoding.encode
        (closedLabelledPlaneInput P input) := by
  exact closedRawBackedLabelledWord_eq input.val
    input.property.1.2.2.1 input.property.1.2.2.2

/-- The complete proof-free output word has polynomial length on the
certified input domain. The eventual TM2 constructor can target this
ordinary bitstring rather than a proof-indexed output type. -/
theorem closedRawBackedLabelledWord_polynomialOutputSize
    {d : ℕ} (P : Presentation d) :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      (planeInputBitEncoding P) bitstringEncoding
      (fun input : PlaneInput P =>
        closedRawBackedLabelledWord input.val) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    closedPlaneInput_polynomialOutputSize_rawBacked P
  refine ⟨constant, exponent, ?_⟩
  intro input
  change (closedRawBackedLabelledWord input.val).length ≤
    constant * ((planeInputBitEncoding P).size input + 1) ^ exponent
  rw [closedRawBackedLabelledWord_planeInput P input]
  exact hbound input

/-- The proof-free shape tables alone have polynomial output length under
the official certified planar-input encoding.  This is the output-size
half of a future constructor machine, with no runtime claim. -/
theorem closedRawShape_polynomialOutputSize
    {d : ℕ} (P : Presentation d) :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      (planeInputBitEncoding P)
      RawShapeCode.bitEncoding
      (fun input : PlaneInput P => closedRawShape input.val) := by
  open Undec.Core.Holant.Complexity in
  have hchange : PolynomiallyBoundedBy
      (fun input : PlaneInput P =>
        RawShapeCode.bitEncoding.size (closedRawShape input.val))
      (fun input : PlaneInput P =>
        closedLabelledRawBackedBitEncoding.size
          (closedLabelledPlaneInput P input)) := by
    refine ⟨1, 1, ?_⟩
    intro input
    have hshape := congrArg List.length
      (closedRawShape_encode_eq_closedShape_rawBacked input.val
        input.property.1.2.2.1 input.property.1.2.2.2)
    have hfull := Diagram.LabelledCode.rawBackedBitEncoding_size
      closedVertexLabelEncoding (closedLabelledPlaneInput P input)
    change closedLabelledRawBackedBitEncoding.size
        (closedLabelledPlaneInput P input) =
      2 * ShapeCode.rawBackedBitEncoding.size
        (closedLabelledPlaneInput P input).shape + 1 +
        (finitePiBitEncoding
          (fun vertex : Fin
            (closedLabelledPlaneInput P input).shape.vertexCount =>
            closedVertexLabelEncoding
              ((closedLabelledPlaneInput P input).shape.arity vertex))).size
          (closedLabelledPlaneInput P input).signatureCode at hfull
    change RawShapeCode.bitEncoding.size (closedRawShape input.val) =
      ShapeCode.rawBackedBitEncoding.size
        (closedLabelledPlaneInput P input).shape at hshape
    change RawShapeCode.bitEncoding.size (closedRawShape input.val) ≤
      1 * (closedLabelledRawBackedBitEncoding.size
        (closedLabelledPlaneInput P input) + 1) ^ 1
    simp only [pow_one, one_mul]
    omega
  exact hchange.trans
    (closedPlaneInput_polynomialOutputSize_rawBacked P)

end Undec.Core.Holant.Bridge
