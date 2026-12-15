module

public import Undec.Core.Holant.Diagram.CodeLabelledVertexExcisionDependentMachine

/-!
# Tensor value of dependent-labelled vertex excision

The surviving vertex index and arity agree with the shape-level excision
signature assignment. The new boundary is the old boundary followed by the
removed vertex's ordered ports.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

private theorem decoded_exciseDependent_signature
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    (input : ValidVertexExcisionInputDependent SignatureCode)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity) :
    (fun vertex : Fin (exciseDependent input).shape.vertexCount =>
      decodeSignature
        ((exciseDependent input).shape.arity vertex)
        ((exciseDependent input).signatureCode vertex)) =
      ShapeCode.exciseVertexSignature
        input.code.shape input.wellFormed
        (fun vertex =>
          decodeSignature (input.code.shape.arity vertex)
            (input.code.signatureCode vertex))
        input.removed := by
  rfl

/-- Dependent-labelled excision evaluates to the semantic vertex cut,
with exposed ports following the original boundary. -/
theorem evaluate_denote_exciseDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidVertexExcisionInputDependent SignatureCode)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity)
    (assignment :
      Fin (input.code.shape.boundaryCount +
        input.code.shape.arity input.removed) →
          Domain domainCardinality) :
    ((exciseDependent input).denote
        (exciseDependent_wellFormed input)
        decodeSignature).evaluate assignment =
      ((input.code.denote input.wellFormed
          decodeSignature).exciseVertex input.removed).evaluate
        (assignment ∘ finSumFinEquiv) := by
  unfold LabelledCode.denote
  rw [decoded_exciseDependent_signature]
  exact ShapeCode.evaluate_denote_exciseVertex
    input.code.shape input.wellFormed
    (fun vertex => decodeSignature (input.code.shape.arity vertex)
      (input.code.signatureCode vertex))
    input.removed assignment

end Undec.Core.Holant.Diagram.LabelledCode
