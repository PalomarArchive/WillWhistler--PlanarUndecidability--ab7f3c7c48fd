module

public import Undec.Core.Holant.Diagram.CodeLabelledGlueFoldDependentMachine
public import Undec.Core.Holant.Diagram.CodeGlueFoldDenotation

/-!
# Tensor value of a fold with arity-dependent labels

Every interface step preserves the vertex arity used to decode its label.
The complete labelled fold therefore denotes the ordered contraction of
the original tensor, independently of the label-code family.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

private theorem decoded_closeSignatureDependent
    {R : Type} {domainCardinality outer arity : ℕ}
    {SignatureCode : ℕ → Type}
    (layout : ShapeCode.InterfaceCode outer arity)
    (labels : (vertex : Fin layout.code.vertexCount) →
      SignatureCode (layout.code.arity vertex))
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n) :
    (fun vertex : Fin layout.glueInterface.vertexCount =>
      decodeSignature (layout.glueInterface.arity vertex)
        (cast (congrArg SignatureCode
          (layout.glueInterface_arity vertex).symm)
          (labels (Fin.cast layout.glueInterface_vertexCount vertex)))) =
      layout.glueInterfaceSignature
        (fun vertex =>
          decodeSignature (layout.code.arity vertex)
            (labels vertex)) := by
  induction arity with
  | zero => rfl
  | succ n induction =>
      exact induction layout.step labels

/-- The dependent-label fold has the same value as the complete ordered
interface contraction, for every finite domain including the empty one. -/
theorem evaluate_denote_glueInterfaceDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidInterfaceGlueInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin (glueInterfaceDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((glueInterfaceDependent input).denote
      (glueInterfaceDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ShapeCode.InterfaceCode.contractFoldValue
        input.shapeInput.arity input.shapeInput.input
        (input.shapeInput.input.code.denote
          input.shapeInput.input.wellFormed
          (fun vertex =>
            decodeSignature
              (input.shapeInput.input.code.arity vertex)
              (input.signatureCode vertex))).evaluate
        assignment := by
  change
    (input.shapeInput.input.glueInterface.denote
      input.shapeInput.input.glueInterface_wellFormed
      (fun vertex =>
        decodeSignature
          (input.shapeInput.input.glueInterface.arity vertex)
          (cast (congrArg SignatureCode
            (input.shapeInput.input.glueInterface_arity vertex).symm)
            (input.signatureCode
              (Fin.cast
                input.shapeInput.input.glueInterface_vertexCount
                vertex))))).evaluate assignment = _
  rw [decoded_closeSignatureDependent]
  exact ShapeCode.InterfaceCode.evaluate_close
    input.shapeInput.arity input.shapeInput.input
    (fun vertex =>
      decodeSignature
        (input.shapeInput.input.code.arity vertex)
        (input.signatureCode vertex)) assignment

end Undec.Core.Holant.Diagram.LabelledCode
