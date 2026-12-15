module

public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionDependentMachine

/-!
# Tensor value of dependent-labelled disjoint union

Each summand retains its vertex arities, so decoding an arity-dependent
label after concatenation gives the transported original vertex tensor.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

private theorem decode_cast
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity)
    (label : SignatureCode sourceArity) :
    decodeSignature targetArity
        (cast (congrArg SignatureCode harity.symm) label) =
      Tensor.castArity harity
        (decodeSignature sourceArity label) := by
  cases harity
  funext assignment
  simp [Tensor.castArity]

theorem decoded_disjointUnionDependent_signature
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    (first second : LabelledCode SignatureCode)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity) :
    (fun vertex : Fin (first.shape.disjointUnion second.shape).vertexCount =>
      decodeSignature
        ((first.shape.disjointUnion second.shape).arity vertex)
        ((disjointUnionDependent first second).signatureCode vertex)) =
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
    simp only [disjointUnionDependent, Fin.addCases_left,
      ShapeCode.disjointUnionSignature, ShapeCode.unionArity]
    exact decode_cast
      (ShapeCode.disjointUnion_arity_castAdd
        first.shape second.shape left)
      decodeSignature (first.signatureCode left)
  · intro right
    simp only [disjointUnionDependent, Fin.addCases_right,
      ShapeCode.disjointUnionSignature, ShapeCode.unionArity]
    exact decode_cast
      (ShapeCode.disjointUnion_arity_natAdd
        first.shape second.shape right)
      decodeSignature (second.signatureCode right)

/-- The open tensor of a dependent-labelled union factors as the product
of the two original open tensors on their respective boundary segments. -/
theorem evaluate_denote_disjointUnionDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (first second : LabelledCode SignatureCode)
    (hfirst : first.shape.WellFormed)
    (hsecond : second.shape.WellFormed)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity)
    (assignment :
      Fin (first.shape.boundaryCount + second.shape.boundaryCount) →
        Domain domainCardinality) :
    ((disjointUnionDependent first second).denote
        (disjointUnionDependent_wellFormed
          first second hfirst hsecond)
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
            ((disjointUnionDependent first second).signatureCode vertex))).evaluate
      assignment = _
  rw [decoded_disjointUnionDependent_signature]
  exact ShapeCode.evaluate_denote_disjointUnion
    first.shape second.shape hfirst hsecond
    (fun vertex => decodeSignature (first.shape.arity vertex)
      (first.signatureCode vertex))
    (fun vertex => decodeSignature (second.shape.arity vertex)
      (second.signatureCode vertex)) assignment

end Undec.Core.Holant.Diagram.LabelledCode
