module

public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertionDependentMachine
public import Undec.Core.Holant.Diagram.CodeLabelledGlueFoldDependentDenotation
public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionDependentDenotation
public import Undec.Core.Holant.Diagram.CodeLabelledVertexExcisionDependentDenotation
public import Undec.Core.Holant.Diagram.CodeLabelledBoundaryReverseDependentDenotation
public import Undec.Core.Holant.Diagram.CodeGlueFoldSumBoundary

/-!
# Tensor value of arity-dependent oriented insertion

The dependent-label insertion machine prepares a valid ordered interface
and closes it by the same complete pairwise fold as the semantic diagram
operation. The value law uses the exact arity-indexed signature decoder at
each surviving host or gadget vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

theorem preparedOrientedUnionDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (preparedOrientedUnionDependent input).shape.WellFormed :=
  disjointUnionDependent_wellFormed
    (exciseDependent input.hostExcision)
    (reverseBoundaryDependent input.gadget)
    (exciseDependent_wellFormed input.hostExcision)
    (reverseBoundaryDependent_wellFormed
      input.gadget input.gadgetWellFormed)

/-- The arity-dependent insertion constructor evaluates to the complete
ordered contraction of its prepared union tensor. This includes zero-width
interfaces, free circles, and empty domains. -/
theorem evaluate_denote_insertOrientedDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ShapeCode.InterfaceCode.contractFoldValue
        (input.host.shape.arity input.removed)
        (prepareOrientedInsertionDependent input).shapeInput.input
        ((preparedOrientedUnionDependent input).denote
          (preparedOrientedUnionDependent_wellFormed input)
          decodeSignature).evaluate assignment := by
  exact evaluate_denote_glueInterfaceDependent
    (prepareOrientedInsertionDependent input)
    decodeSignature assignment

/-- The prepared dependent-label tensor is the product of the cut host
tensor and the gadget tensor read in reversed boundary order. -/
theorem evaluate_denote_preparedOrientedUnionDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin (preparedOrientedUnionDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((preparedOrientedUnionDependent input).denote
      (preparedOrientedUnionDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ((exciseDependent input.hostExcision).denote
        (exciseDependent_wellFormed input.hostExcision)
        decodeSignature).evaluate
          (assignment ∘ Fin.castAdd input.gadget.shape.boundaryCount) *
      (input.gadget.denote input.gadgetWellFormed
        decodeSignature).evaluate
          ((assignment ∘
            Fin.natAdd
              (exciseDependent input.hostExcision).shape.boundaryCount) ∘
                Fin.revPerm) := by
  have hunion := evaluate_denote_disjointUnionDependent
    (exciseDependent input.hostExcision)
    (reverseBoundaryDependent input.gadget)
    (exciseDependent_wellFormed input.hostExcision)
    (reverseBoundaryDependent_wellFormed input.gadget
      input.gadgetWellFormed)
    decodeSignature assignment
  have hreverse := evaluate_denote_reverseBoundaryDependent
    input.gadget input.gadgetWellFormed decodeSignature
    (assignment ∘
      Fin.natAdd
        (exciseDependent input.hostExcision).shape.boundaryCount)
  exact hunion.trans
    (congrArg
      (fun value : R =>
        ((exciseDependent input.hostExcision).denote
          (exciseDependent_wellFormed input.hostExcision)
          decodeSignature).evaluate
            (assignment ∘ Fin.castAdd input.gadget.shape.boundaryCount) *
          value)
      hreverse)

/-- The arity-dependent insertion machine evaluates to the ordered
contraction of the excised host tensor and the reversed gadget tensor. -/
theorem evaluate_denote_insertOrientedDependent_factorized
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ShapeCode.InterfaceCode.contractFoldValue
        (input.host.shape.arity input.removed)
        (prepareOrientedInsertionDependent input).shapeInput.input
        (fun boundaryAssignment =>
          ((exciseDependent input.hostExcision).denote
            (exciseDependent_wellFormed input.hostExcision)
            decodeSignature).evaluate
              (boundaryAssignment ∘
                Fin.castAdd input.gadget.shape.boundaryCount) *
          (input.gadget.denote input.gadgetWellFormed
            decodeSignature).evaluate
              ((boundaryAssignment ∘
                Fin.natAdd
                  (exciseDependent input.hostExcision).shape.boundaryCount) ∘
                    Fin.revPerm))
        assignment := by
  have hprepared :
      ((preparedOrientedUnionDependent input).denote
        (preparedOrientedUnionDependent_wellFormed input)
        decodeSignature).evaluate =
        fun boundaryAssignment =>
          ((exciseDependent input.hostExcision).denote
            (exciseDependent_wellFormed input.hostExcision)
            decodeSignature).evaluate
              (boundaryAssignment ∘
                Fin.castAdd input.gadget.shape.boundaryCount) *
          (input.gadget.denote input.gadgetWellFormed
            decodeSignature).evaluate
              ((boundaryAssignment ∘
                Fin.natAdd
                  (exciseDependent input.hostExcision).shape.boundaryCount) ∘
                    Fin.revPerm) := by
    funext boundaryAssignment
    exact evaluate_denote_preparedOrientedUnionDependent
      input decodeSignature boundaryAssignment
  exact (evaluate_denote_insertOrientedDependent
    input decodeSignature assignment).trans
      (congrArg
        (fun value =>
          ShapeCode.InterfaceCode.contractFoldValue
            (input.host.shape.arity input.removed)
            (prepareOrientedInsertionDependent input).shapeInput.input
            value assignment)
        hprepared)

/-- Direct finite sum for the value of dependent-label insertion. Each
summand assigns the same domain values to the exposed host ports and the
corresponding reversed gadget boundary positions. -/
theorem evaluate_denote_insertOrientedDependent_sum
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ∑ ports : Fin (input.host.shape.arity input.removed) →
          Domain domainCardinality,
        let boundaryAssignment :=
          ShapeCode.InterfaceCode.matchedInterfaceAssignment
            (input.host.shape.arity input.removed)
            (prepareOrientedInsertionDependent input).shapeInput.input
            (assignment ∘
              (finCongr
                (ShapeCode.InterfaceCode.close_boundaryCount
                  (input.host.shape.arity input.removed)
                  (prepareOrientedInsertionDependent input).shapeInput.input)).symm)
            ports
        ((exciseDependent input.hostExcision).denote
          (exciseDependent_wellFormed input.hostExcision)
          decodeSignature).evaluate
            (boundaryAssignment ∘
              Fin.castAdd input.gadget.shape.boundaryCount) *
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate
            ((boundaryAssignment ∘
              Fin.natAdd
                (exciseDependent input.hostExcision).shape.boundaryCount) ∘
                Fin.revPerm) := by
  exact (evaluate_denote_insertOrientedDependent_factorized
    input decodeSignature assignment).trans
      (ShapeCode.InterfaceCode.contractFoldValue_eq_sum_matched
        (input.host.shape.arity input.removed)
        (prepareOrientedInsertionDependent input).shapeInput.input
        (fun boundaryAssignment =>
          ((exciseDependent input.hostExcision).denote
            (exciseDependent_wellFormed input.hostExcision)
            decodeSignature).evaluate
              (boundaryAssignment ∘
                Fin.castAdd input.gadget.shape.boundaryCount) *
          (input.gadget.denote input.gadgetWellFormed
            decodeSignature).evaluate
              ((boundaryAssignment ∘
                Fin.natAdd
                  (exciseDependent input.hostExcision).shape.boundaryCount) ∘
                    Fin.revPerm))
        assignment)

end Undec.Core.Holant.Diagram.LabelledCode
