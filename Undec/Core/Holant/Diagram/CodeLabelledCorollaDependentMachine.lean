module

public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine
public import Undec.Core.Holant.Diagram.OrderedGadgetCorolla
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Fixed-arity dependent-labelled corollas

For each fixed arity, a finite machine prints the planar radial shape and
copies one encoded vertex label into its singleton table. The machine may
depend on the fixed arity; there is no claim of polynomial time when an
unbounded arity is supplied only as a binary numeral.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- One arity-dependent vertex with `arity` ordered external wires. -/
def corollaDependent
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    LabelledCode SignatureCode where
  shape := ShapeCode.corolla arity
  signatureCode := fun _ => label

theorem corollaDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    (corollaDependent arity label).shape.WellFormed :=
  ShapeCode.corolla_wellFormed arity

theorem corollaDependent_isComponentwiseOuterPlane
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    (Undec.Core.Holant.Source.canonicalMap
      (corollaDependent arity label).shape
      (corollaDependent_wellFormed arity label)).HasTotalGenus 0 :=
  ShapeCode.canonicalMap_corolla_hasTotalGenus_zero arity

/-- A label at the radial vertex reads the external assignment in reverse
order. The typed corolla compensates for this when it starts from an
external tensor; this law exposes the label-level convention directly. -/
theorem evaluate_denote_corollaDependent
    {R : Type} [CommSemiring R]
    {domainCardinality : ℕ} {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment : Fin arity → Domain domainCardinality) :
    ((corollaDependent arity label).denote
      (corollaDependent_wellFormed arity label)
      decodeSignature).evaluate assignment =
      decodeSignature arity label
        (assignment ∘ Fin.revPerm) := by
  let tensor : Signature R domainCardinality arity :=
    fun values => decodeSignature arity label (values ∘ Fin.revPerm)
  let gadget := OrderedGadget.corolla domainCardinality arity tensor
  have hboundary : assignment ∘ gadget.boundaryEquiv =
      assignment := by
    funext boundary
    exact congrArg assignment
      (Fin.ext (gadget.boundaryEquiv_val boundary))
  have hsignature : gadget.signature =
      fun _ => decodeSignature arity label := by
    funext vertex values
    simp [gadget, tensor, OrderedGadget.corolla,
      Function.comp_def, Fin.revPerm_apply, Fin.rev_rev]
  have h := OrderedGadget.evaluate_corolla
    domainCardinality arity tensor assignment
  change gadget.evaluate assignment = tensor assignment at h
  unfold OrderedGadget.evaluate at h
  rw [hboundary, hsignature] at h
  exact h

/-- If the encoded vertex label already compensates for the radial
boundary reversal, the resulting open corolla realizes the given tensor
in its declared external-port order. -/
theorem evaluate_denote_corollaDependent_of_reversedLabel
    {R : Type} [CommSemiring R]
    {domainCardinality : ℕ} {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (tensor : Signature R domainCardinality arity)
    (hlabel : ∀ values,
      decodeSignature arity label values =
        tensor (values ∘ Fin.revPerm))
    (assignment : Fin arity → Domain domainCardinality) :
    ((corollaDependent arity label).denote
      (corollaDependent_wellFormed arity label)
      decodeSignature).evaluate assignment =
      tensor assignment := by
  rw [evaluate_denote_corollaDependent, hlabel]
  congr 1
  funext port
  simp [Function.comp_def, Fin.revPerm_apply, Fin.rev_rev]

/-- The fixed-type flat code of a corolla is a constant shape paired
with a singleton label list. -/
theorem flat_corollaDependent
    {α : Type} (arity : ℕ) (label : α) :
    flat α (corollaDependent arity label) =
      (ShapeCode.corolla arity, [label]) := by
  rfl

/-- A standard finite two-tape program which prints a fixed radial shape
and frames the supplied label as a singleton list. -/
private noncomputable def flatCorollaProgram
    {α : Type} (encoding : BitEncoding α) (arity : ℕ) :
    Program α (ShapeCode × List α)
      encoding (flatEncoding encoding) :=
  (constant encoding ShapeCode.rawBackedBitEncoding
    (ShapeCode.corolla arity)).fanout
      (singletonFramedList encoding)

private theorem flatCorolla_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding : (arity : ℕ) → BitEncoding (SignatureCode arity))
    (arity : ℕ) (label : SignatureCode arity) :
    (flatEncoding (signatureEncoding arity)).encode (ShapeCode.corolla arity, [label]) =
      (rawBackedBitEncoding signatureEncoding).encode (corollaDependent arity label) := by
  let shapeBits := productFirstFrame (ShapeCode.rawBackedBitEncoding.encode (ShapeCode.corolla arity))
  change shapeBits ++ (listBitEncoding (signatureEncoding arity)).encode [label] =
    shapeBits ++ (listBitEncoding bitstringEncoding).encode [(signatureEncoding arity).encode label]
  exact congrArg (shapeBits ++ ·) (listBitEncoding_encode_map_of_encode_eq
    (signatureEncoding arity) bitstringEncoding (signatureEncoding arity).encode
    (fun _ => rfl) [label]).symm

/-- For each fixed arity, a finite standard two-tape machine constructs a
dependent-labelled corolla under its raw-backed output encoding. -/
noncomputable def corollaDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (arity : ℕ) :
    Program (SignatureCode arity) (LabelledCode SignatureCode)
      (signatureEncoding arity)
      (rawBackedBitEncoding signatureEncoding) where
  run := corollaDependent arity
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := corollaDependent arity)
      (raw :=
        (flatCorollaProgram
          (signatureEncoding arity) arity).outputSize)
    · intro label
      rfl
    · exact flatCorolla_encode signatureEncoding arity
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := corollaDependent arity)
      (raw :=
        (flatCorollaProgram
          (signatureEncoding arity) arity).polytime)
    · intro label
      rfl
    · exact flatCorolla_encode signatureEncoding arity

/-- For each fixed arity, the native dependency-ordered output also has
polynomial length in the supplied label word. This is a size comparison;
the finite machine emits the raw-backed output representation. -/
theorem corollaDependent_polynomialOutputSize_direct
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (arity : ℕ) :
    PolynomialOutputSize
      (signatureEncoding arity)
      (bitEncoding signatureEncoding)
      (corollaDependent arity) := by
  have outputComparison :
      PolynomiallyBoundedBy
        (fun label : SignatureCode arity =>
          (bitEncoding signatureEncoding).size
            (corollaDependent arity label))
        (fun label =>
          (rawBackedBitEncoding signatureEncoding).size
            (corollaDependent arity label)) := by
    refine ⟨250001, 3, ?_⟩
    intro label
    exact direct_size_le_rawBacked_cubic
      signatureEncoding _
  exact outputComparison.trans
    (corollaDependentProgramRawBacked
      signatureEncoding arity).outputSize

/-- Every radial corolla output pays at least one raw-backed bit per
external port. This is the size obligation a variable-arity constructor
must charge to its input. -/
theorem corollaDependent_arity_le_rawBacked_size
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (arity : ℕ) (label : SignatureCode arity) :
    arity ≤
      (rawBackedBitEncoding signatureEncoding).size
        (corollaDependent arity label) := by
  have hshape :
      arity ≤ ShapeCode.rawBackedBitEncoding.size
        (ShapeCode.corolla arity) := by
    change
      (ShapeCode.corolla arity).boundaryCount ≤
        RawShapeCode.bitEncoding.size
          (RawShapeCode.ofShapeCode
            (ShapeCode.corolla arity))
    exact (RawShapeCode.ofShapeCode_tablesWellSized
      (ShapeCode.corolla arity)).boundaryCount_le_bitSize
  have hshapeFull :
      ShapeCode.rawBackedBitEncoding.size
          (ShapeCode.corolla arity) ≤
        (rawBackedBitEncoding signatureEncoding).size
          (corollaDependent arity label) := by
    rw [rawBackedBitEncoding_size]
    change _ ≤
      2 * ShapeCode.rawBackedBitEncoding.size
        (ShapeCode.corolla arity) + 1 + _
    omega
  exact hshape.trans hshapeFull

end Undec.Core.Holant.Diagram.LabelledCode
