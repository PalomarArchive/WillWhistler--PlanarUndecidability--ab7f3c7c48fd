module

public import Undec.Core.Holant.Diagram.CodeLabelledRawBackedEncoding
public import Undec.Core.Holant.Diagram.CodeRawBackedEncoding
public import Undec.Core.Holant.Diagram.CodeDisjoint
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Source.DisjointUnionGenus

/-!
# Polynomial-time disjoint union of constant-type labelled codes

A labelled code with labels in one fixed type has exactly the same bits as a
shape paired with its flat list of vertex labels. This lets the existing
shape disjoint-union machine and opaque framed-list append machine act in
parallel. The bit equalities below transport their finite TM2 witness to the
dependent labelled-code type; no cost is assigned to evaluating a Lean
function on the labels.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Concatenate the vertex labels in the two canonical vertex segments. -/
def disjointUnionConstant {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    LabelledCode (fun _ => α) where
  shape := first.shape.disjointUnion second.shape
  signatureCode := Fin.append first.signatureCode second.signatureCode

@[simp]
theorem disjointUnionConstant_shape {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    (disjointUnionConstant first second).shape =
      first.shape.disjointUnion second.shape :=
  rfl

/-- Validity of the two shapes is preserved by labelled disjoint union. -/
theorem disjointUnionConstant_wellFormed {α : Type}
    (first second : LabelledCode (fun _ => α))
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed) :
    (disjointUnionConstant first second).shape.WellFormed :=
  ShapeCode.disjointUnion_wellFormed hfirst hsecond

/-- The canonical embedding of a labelled union is componentwise planar
when both operand embeddings are. -/
theorem disjointUnionConstant_isComponentwiseOuterPlane
    {α : Type}
    (first second : LabelledCode (fun _ => α))
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed)
    (hfirstPlane :
      (Undec.Core.Holant.Source.canonicalMap first.shape hfirst).HasTotalGenus 0)
    (hsecondPlane :
      (Undec.Core.Holant.Source.canonicalMap second.shape hsecond).HasTotalGenus 0) :
    (Undec.Core.Holant.Source.canonicalMap
      (disjointUnionConstant first second).shape
      (disjointUnionConstant_wellFormed first second hfirst hsecond)).HasTotalGenus 0 :=
  Undec.Core.Holant.Source.ShapeCode.disjointUnion_isComponentwiseOuterPlane
    first.shape second.shape hfirst hsecond hfirstPlane hsecondPlane

/-- An arity-indexed decoder commutes with transport across equal arities. -/
private theorem decodeSignature_cast
    {R : Type} {domainCardinality : ℕ} {α : Type}
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (decodeSignature :
      (arity : ℕ) → α → Signature R domainCardinality arity)
    (label : α) :
    decodeSignature targetArity label =
      Tensor.castArity harity
        (decodeSignature sourceArity label) := by
  cases harity
  funext assignment
  simp [Tensor.castArity]

/-- Decoding the concatenated labels gives exactly the signature assignment
used by semantic disjoint union. -/
private theorem decoded_disjointUnionConstant_signature
    {R : Type} {domainCardinality : ℕ} {α : Type}
    (first second : LabelledCode (fun _ => α))
    (decodeSignature :
      (arity : ℕ) → α → Signature R domainCardinality arity) :
    (fun vertex : Fin (first.shape.disjointUnion second.shape).vertexCount =>
      decodeSignature
        ((first.shape.disjointUnion second.shape).arity vertex)
        ((disjointUnionConstant first second).signatureCode vertex)) =
      ShapeCode.disjointUnionSignature first.shape second.shape
        (fun vertex =>
          decodeSignature (first.shape.arity vertex)
            (first.signatureCode vertex))
        (fun vertex =>
          decodeSignature (second.shape.arity vertex)
            (second.signatureCode vertex)) := by
  funext vertex
  refine Fin.addCases ?_ ?_ vertex
  · intro left
    simp only [disjointUnionConstant, Fin.append_left,
      ShapeCode.disjointUnionSignature, Fin.addCases_left,
      ShapeCode.unionArity]
    exact decodeSignature_cast
      (ShapeCode.disjointUnion_arity_castAdd
        first.shape second.shape left)
      decodeSignature (first.signatureCode left)
  · intro right
    simp only [disjointUnionConstant, Fin.append_right,
      ShapeCode.disjointUnionSignature, Fin.addCases_right,
      ShapeCode.unionArity]
    exact decodeSignature_cast
      (ShapeCode.disjointUnion_arity_natAdd
        first.shape second.shape right)
      decodeSignature (second.signatureCode right)

/-- The complete open tensor of a labelled union factors as the product of
its operand tensors, with boundary assignments restricted to their segments. -/
theorem evaluate_denote_disjointUnionConstant
    {R : Type} {domainCardinality : ℕ} {α : Type}
    [CommSemiring R]
    (first second : LabelledCode (fun _ => α))
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed)
    (decodeSignature :
      (arity : ℕ) → α → Signature R domainCardinality arity)
    (assignment :
      Fin (first.shape.boundaryCount + second.shape.boundaryCount) →
        Domain domainCardinality) :
    ((disjointUnionConstant first second).denote
        (disjointUnionConstant_wellFormed first second hfirst hsecond)
        decodeSignature).evaluate assignment =
      (first.denote hfirst decodeSignature).evaluate
          (assignment ∘ Fin.castAdd second.shape.boundaryCount) *
        (second.denote hsecond decodeSignature).evaluate
          (assignment ∘ Fin.natAdd first.shape.boundaryCount) := by
  change
    ((first.shape.disjointUnion second.shape).denote
        (ShapeCode.disjointUnion_wellFormed hfirst hsecond)
        (fun vertex =>
          decodeSignature
            ((first.shape.disjointUnion second.shape).arity vertex)
            ((disjointUnionConstant first second).signatureCode vertex))).evaluate
      assignment = _
  rw [decoded_disjointUnionConstant_signature]
  exact ShapeCode.evaluate_denote_disjointUnion
    first.shape second.shape hfirst hsecond
    (fun vertex => decodeSignature (first.shape.arity vertex)
      (first.signatureCode vertex))
    (fun vertex => decodeSignature (second.shape.arity vertex)
      (second.signatureCode vertex)) assignment

/-- Product encoding of a shape and its ordinary list of fixed-type labels. -/
def flatEncoding {α : Type} (encoding : BitEncoding α) :
    BitEncoding (ShapeCode × List α) :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding
    (listBitEncoding encoding)

/-- Forget the dependent table type, retaining the exact vertex order. -/
def flat (α : Type) (code : LabelledCode (fun _ => α)) :
    ShapeCode × List α :=
  (code.shape, List.ofFn code.signatureCode)

private theorem finitePi_constant_encode {α : Type}
    (encoding : BitEncoding α)
    {n : ℕ} (table : Fin n → α) :
    (finitePiBitEncoding (fun _ : Fin n => encoding)).encode table =
      (listBitEncoding encoding).encode (List.ofFn table) := by
  change (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index => encoding.encode (table index)) = _
  simpa only [List.map_ofFn, Function.comp_def] using
    listBitEncoding_encode_map_of_encode_eq
    encoding bitstringEncoding encoding.encode (fun _ => rfl)
      (List.ofFn table)

/-- Flattening a constant-type vertex table changes no input bit. -/
theorem rawBacked_encode_eq_flat {α : Type}
    (encoding : BitEncoding α)
    (code : LabelledCode (fun _ => α)) :
    (flatEncoding encoding).encode (flat α code) =
      (rawBackedBitEncoding (fun _ => encoding)).encode code := by
  change
    (prodBitEncoding ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).encode
        (code.shape, List.ofFn code.signatureCode) =
    (prodBitEncoding ShapeCode.rawBackedBitEncoding
      bitstringEncoding).encode
        (code.shape,
          (finitePiBitEncoding
            (fun _ : Fin code.shape.vertexCount => encoding)).encode
              code.signatureCode)
  simp only [prodBitEncoding_encode]
  rw [finitePi_constant_encode]
  rfl

theorem flat_disjointUnionConstant {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    flat α (disjointUnionConstant first second) =
      (first.shape.disjointUnion second.shape,
        (List.ofFn first.signatureCode) ++
          List.ofFn second.signatureCode) := by
  simp only [flat, disjointUnionConstant,
    List.ofFn_fin_append]

/-- A standard-bit structured program on the flat representation. Its shape
and label operations run in parallel after finite product routing. -/
private noncomputable def flatDisjointUnionProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      ((ShapeCode × List α) × (ShapeCode × List α))
      (ShapeCode × List α)
      (prodBitEncoding (flatEncoding encoding)
        (flatEncoding encoding))
      (flatEncoding encoding) := by
  let getFirst :=
    projectFirst (flatEncoding encoding) (flatEncoding encoding)
  let getSecond :=
    projectSecond (flatEncoding encoding) (flatEncoding encoding)
  let firstShape :=
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getFirst
  let secondShape :=
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getSecond
  let firstLabels :=
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getFirst
  let secondLabels :=
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getSecond
  let shapePair := firstShape.fanout secondShape
  let labelPair := firstLabels.fanout secondLabels
  let operation :=
    ShapeCode.disjointUnionProgramRawBacked.parallel
      (appendFramedList encoding)
  exact (operation.comp (shapePair.fanout labelPair)).transport
    (fun input =>
      (input.1.1.disjointUnion input.2.1,
        input.1.2 ++ input.2.2))
    (fun _ => rfl)

private theorem flatDisjointUnionProgram_run {α : Type}
    (encoding : BitEncoding α)
    (input : (ShapeCode × List α) × (ShapeCode × List α)) :
    (flatDisjointUnionProgram encoding).run input =
      (input.1.1.disjointUnion input.2.1,
        input.1.2 ++ input.2.2) :=
  rfl

/-- A concrete standard two-tape machine for labelled disjoint union under
the raw-backed shape and flat vertex-label encoding. -/
noncomputable def disjointUnionConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (LabelledCode (fun _ => α) × LabelledCode (fun _ => α))
      (LabelledCode (fun _ => α))
      (prodBitEncoding
        (rawBackedBitEncoding (fun _ => encoding))
        (rawBackedBitEncoding (fun _ => encoding)))
      (rawBackedBitEncoding (fun _ => encoding)) where
  run input := disjointUnionConstant input.1 input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
          (flat α input.1, flat α input.2))
      (function := fun input =>
        disjointUnionConstant input.1 input.2)
      (raw := (flatDisjointUnionProgram encoding).outputSize)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat]
    · intro input
      rcases input with ⟨first, second⟩
      change (flatEncoding encoding).encode
          (first.shape.disjointUnion second.shape,
            List.ofFn first.signatureCode ++
              List.ofFn second.signatureCode) = _
      rw [← flat_disjointUnionConstant]
      exact rawBacked_encode_eq_flat encoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
          (flat α input.1, flat α input.2))
      (function := fun input =>
        disjointUnionConstant input.1 input.2)
      (raw := (flatDisjointUnionProgram encoding).polytime)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat]
    · intro input
      rcases input with ⟨first, second⟩
      change (flatEncoding encoding).encode
          (first.shape.disjointUnion second.shape,
            List.ofFn first.signatureCode ++
              List.ofFn second.signatureCode) = _
      rw [← flat_disjointUnionConstant]
      exact rawBacked_encode_eq_flat encoding _

/-- The raw-backed encoding of a pair of labelled codes has polynomial size
in their native encoded pair, uniformly over the labels. -/
private theorem rawBackedPair_size_bound {α : Type}
    (encoding : BitEncoding α) :
    EncodingSizeBoundedBy
      (prodBitEncoding
        (rawBackedBitEncoding (fun _ => encoding))
        (rawBackedBitEncoding (fun _ => encoding)))
      (prodBitEncoding
        (bitEncoding (fun _ => encoding))
        (bitEncoding (fun _ => encoding))) := by
  let direct := bitEncoding (fun _ => encoding)
  let raw := rawBackedBitEncoding (fun _ => encoding)
  let pairDirect := prodBitEncoding direct direct
  refine ⟨6004, 3, ?_⟩
  intro input
  rcases input with ⟨first, second⟩
  have hfirst := rawBacked_size_le_direct_cubic
    (fun _ => encoding) first
  have hsecond := rawBacked_size_le_direct_cubic
    (fun _ => encoding) second
  have hfirstLe : direct.size first ≤
      pairDirect.size (first, second) := by
    rw [show pairDirect.size (first, second) =
      2 * direct.size first + 1 + direct.size second from
        prodBitEncoding_size _ _ _]
    omega
  have hsecondLe : direct.size second ≤
      pairDirect.size (first, second) := by
    rw [show pairDirect.size (first, second) =
      2 * direct.size first + 1 + direct.size second from
        prodBitEncoding_size _ _ _]
    omega
  have hfirstPow :
      (direct.size first + 1) ^ 3 ≤
        (pairDirect.size (first, second) + 1) ^ 3 := by
    gcongr
  have hsecondPow :
      (direct.size second + 1) ^ 3 ≤
        (pairDirect.size (first, second) + 1) ^ 3 := by
    gcongr
  have hpositive :
      1 ≤ (pairDirect.size (first, second) + 1) ^ 3 := by
    exact Nat.one_le_pow 3 _ (by omega)
  simp only [pairDirect, prodBitEncoding_size] at hfirstPow hsecondPow hpositive
  simp only [prodBitEncoding_size]
  dsimp only [direct, raw] at hfirstPow hsecondPow hpositive
  omega

/-- The same operation has polynomial output length under the native
dependent-table encoding. This is a size claim; the TM2 above uses the
raw-backed representation. -/
theorem disjointUnionConstant_polynomialOutputSize_direct {α : Type}
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (prodBitEncoding
        (bitEncoding (fun _ => encoding))
        (bitEncoding (fun _ => encoding)))
      (bitEncoding (fun _ => encoding))
      (fun input :
        LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
          disjointUnionConstant input.1 input.2) := by
  let direct := bitEncoding (fun _ => encoding)
  let raw := rawBackedBitEncoding (fun _ => encoding)
  have outputComparison :
      PolynomiallyBoundedBy
        (fun input :
          LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
            direct.size (disjointUnionConstant input.1 input.2))
        (fun input =>
          raw.size (disjointUnionConstant input.1 input.2)) := by
    refine ⟨250001, 3, ?_⟩
    intro input
    exact direct_size_le_rawBacked_cubic
      (fun _ => encoding) _
  exact (outputComparison.trans
      (disjointUnionConstantProgramRawBacked encoding).outputSize).trans
    (rawBackedPair_size_bound encoding)

end Undec.Core.Holant.Diagram.LabelledCode
