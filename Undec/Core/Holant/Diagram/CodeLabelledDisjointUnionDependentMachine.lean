module

public import Undec.Core.Holant.Diagram.CodeLabelledWordEncoding
public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine

/-!
# Disjoint union with arity-dependent vertex labels

The raw-backed dependent encoder frames each label's serialized word.
Disjoint union preserves the arity of each vertex. We therefore carry those
words through the existing fixed-type disjoint-union machine, which appends
the two label lists without looking inside either label.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Concatenate two labelled codes, transporting each label across the
corresponding equality of vertex arities. -/
def disjointUnionDependent {SignatureCode : ℕ → Type}
    (first second : LabelledCode SignatureCode) :
    LabelledCode SignatureCode where
  shape := first.shape.disjointUnion second.shape
  signatureCode :=
    Fin.addCases
      (fun vertex =>
        cast (congrArg SignatureCode
          (ShapeCode.disjointUnion_arity_castAdd
            first.shape second.shape vertex).symm)
          (first.signatureCode vertex))
      (fun vertex =>
        cast (congrArg SignatureCode
          (ShapeCode.disjointUnion_arity_natAdd
            first.shape second.shape vertex).symm)
          (second.signatureCode vertex))

theorem disjointUnionDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (first second : LabelledCode SignatureCode)
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed) :
    (disjointUnionDependent first second).shape.WellFormed :=
  ShapeCode.disjointUnion_wellFormed hfirst hsecond

theorem disjointUnionDependent_isComponentwiseOuterPlane
    {SignatureCode : ℕ → Type}
    (first second : LabelledCode SignatureCode)
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed)
    (hfirstPlane :
      (Undec.Core.Holant.Source.canonicalMap first.shape hfirst).HasTotalGenus 0)
    (hsecondPlane :
      (Undec.Core.Holant.Source.canonicalMap second.shape hsecond).HasTotalGenus 0) :
    (Undec.Core.Holant.Source.canonicalMap
      (disjointUnionDependent first second).shape
      (disjointUnionDependent_wellFormed first second hfirst hsecond)).HasTotalGenus 0 :=
  Undec.Core.Holant.Source.ShapeCode.disjointUnion_isComponentwiseOuterPlane
    first.shape second.shape hfirst hsecond hfirstPlane hsecondPlane

private theorem encode_cast
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (label : SignatureCode sourceArity) :
    (signatureEncoding targetArity).encode
      (cast (congrArg SignatureCode harity.symm) label) =
        (signatureEncoding sourceArity).encode label := by
  cases harity
  rfl

/-- Encoding a dependent union as opaque vertex words gives precisely the
fixed-type word union. This includes the nullary and empty-vertex cases. -/
theorem codeWords_disjointUnionDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (first second : LabelledCode SignatureCode) :
    codeWords signatureEncoding
        (disjointUnionDependent first second) =
      disjointUnionConstant
        (codeWords signatureEncoding first)
        (codeWords signatureEncoding second) := by
  simp only [codeWords, disjointUnionDependent,
    disjointUnionConstant, LabelledCode.mk.injEq]
  constructor
  · trivial
  · apply heq_of_eq
    funext vertex
    refine Fin.addCases ?_ ?_ vertex
    · intro left
      simp only [Fin.addCases_left, Fin.append_left]
      exact encode_cast signatureEncoding
        (ShapeCode.disjointUnion_arity_castAdd
          first.shape second.shape left)
        (first.signatureCode left)
    · intro right
      simp only [Fin.addCases_right, Fin.append_right]
      exact encode_cast signatureEncoding
        (ShapeCode.disjointUnion_arity_natAdd
          first.shape second.shape right)
        (second.signatureCode right)

/-- A standard two-tape finite machine for disjoint union under arbitrary
arity-dependent vertex-label encoders. Its labels are routed as opaque
framed words, while the shape machine handles the numeric tables. -/
noncomputable def disjointUnionDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (LabelledCode SignatureCode × LabelledCode SignatureCode)
      (LabelledCode SignatureCode)
      (prodBitEncoding
        (rawBackedBitEncoding signatureEncoding)
        (rawBackedBitEncoding signatureEncoding))
      (rawBackedBitEncoding signatureEncoding) where
  run input := disjointUnionDependent input.1 input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        LabelledCode SignatureCode × LabelledCode SignatureCode =>
          (codeWords signatureEncoding input.1,
            codeWords signatureEncoding input.2))
      (function := fun input =>
        disjointUnionDependent input.1 input.2)
      (raw := (disjointUnionConstantProgramRawBacked bitstringEncoding).outputSize)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode,
        rawBacked_encode_eq_codeWords]
    · intro input
      rcases input with ⟨first, second⟩
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (disjointUnionConstant
            (codeWords signatureEncoding first)
            (codeWords signatureEncoding second)) =
          (rawBackedBitEncoding signatureEncoding).encode
            (disjointUnionDependent first second)
      rw [← codeWords_disjointUnionDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        LabelledCode SignatureCode × LabelledCode SignatureCode =>
          (codeWords signatureEncoding input.1,
            codeWords signatureEncoding input.2))
      (function := fun input =>
        disjointUnionDependent input.1 input.2)
      (raw := (disjointUnionConstantProgramRawBacked bitstringEncoding).polytime)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode,
        rawBacked_encode_eq_codeWords]
    · intro input
      rcases input with ⟨first, second⟩
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (disjointUnionConstant
            (codeWords signatureEncoding first)
            (codeWords signatureEncoding second)) =
          (rawBackedBitEncoding signatureEncoding).encode
            (disjointUnionDependent first second)
      rw [← codeWords_disjointUnionDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _

end Undec.Core.Holant.Diagram.LabelledCode
