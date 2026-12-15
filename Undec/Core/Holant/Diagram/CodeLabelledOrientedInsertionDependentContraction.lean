module

public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertionDependentDenotation

/-!
# Flat tensor formula for dependent-label oriented insertion

The dependent-label matched interface assignment from the glue fold is identified with
ordinary concatenation on the exposed host boundary and the corresponding
ordered gadget ports. This removes layout-specific casts from the value law.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

private theorem preparedMatched_outerLeft
    {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (outer : Fin input.host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (input.host.shape.arity input.removed) →
      Domain domainCardinality) :
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (input.host.shape.arity input.removed)
      (prepareOrientedInsertionDependent input).shapeInput.input outer ports) ∘
        Fin.castAdd input.gadget.shape.boundaryCount =
      Fin.append outer ports := by
  let prepared := (prepareOrientedInsertionDependent input).shapeInput.input
  funext index
  have hindex :
      (Fin.castAdd input.gadget.shape.boundaryCount index :
        Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.castAdd (input.host.shape.arity input.removed) index) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (input.host.shape.arity input.removed) prepared outer ports
        (Fin.castAdd input.gadget.shape.boundaryCount index) =
      Fin.append outer ports index
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_outerLeft
      (input.host.shape.arity input.removed) prepared outer ports) index

private theorem preparedMatched_right
    {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (outer : Fin input.host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (input.host.shape.arity input.removed) →
      Domain domainCardinality) :
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (input.host.shape.arity input.removed)
      (prepareOrientedInsertionDependent input).shapeInput.input outer ports) ∘
        Fin.natAdd
          (input.host.shape.boundaryCount +
            input.host.shape.arity input.removed) =
      ports ∘ finCongr input.interfaceEq := by
  let prepared := (prepareOrientedInsertionDependent input).shapeInput.input
  funext index
  have hindex :
      (Fin.natAdd
        (input.host.shape.boundaryCount +
          input.host.shape.arity input.removed)
        index : Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.natAdd
          (input.host.shape.boundaryCount +
            input.host.shape.arity input.removed)
          (finCongr input.interfaceEq index)) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (input.host.shape.arity input.removed) prepared outer ports
        (Fin.natAdd
          (input.host.shape.boundaryCount +
            input.host.shape.arity input.removed) index) =
      ports (finCongr input.interfaceEq index)
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_rightBlock
      (input.host.shape.arity input.removed) prepared outer ports)
    (finCongr input.interfaceEq index)

/-- The dependent-label insertion's value is one ordinary sum over the selected
host vertex's ports. The gadget's complete boundary is reversed. -/
theorem evaluate_denote_insertOrientedDependent_contraction
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      ∑ ports : Fin (input.host.shape.arity input.removed) →
          Domain domainCardinality,
        ((exciseDependent input.hostExcision).denote
          (exciseDependent_wellFormed input.hostExcision)
          decodeSignature).evaluate
            (Fin.append
              (assignment ∘
                (finCongr
                  (insertOrientedDependent_boundaryCount input)).symm)
              ports) *
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) := by
  rw [evaluate_denote_insertOrientedDependent_sum]
  apply Finset.sum_congr rfl
  intro ports _hports
  let prepared := (prepareOrientedInsertionDependent input).shapeInput.input
  have houter :
      (assignment ∘
        (finCongr
          (ShapeCode.InterfaceCode.close_boundaryCount
            (input.host.shape.arity input.removed) prepared)).symm) =
        assignment ∘
          (finCongr
            (insertOrientedDependent_boundaryCount input)).symm := by
    funext boundary
    apply congrArg assignment
    apply Fin.ext
    rfl
  simp only [houter]
  have hleft := preparedMatched_outerLeft input
    (assignment ∘
      (finCongr
        (insertOrientedDependent_boundaryCount input)).symm) ports
  have hright := preparedMatched_right input
    (assignment ∘
      (finCongr
        (insertOrientedDependent_boundaryCount input)).symm) ports
  exact congrArg₂ (fun left right : R => left * right)
    (congrArg
      (fun values =>
        ((exciseDependent input.hostExcision).denote
          (exciseDependent_wellFormed input.hostExcision)
          decodeSignature).evaluate values)
      hleft)
    (congrArg
      (fun values =>
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate (values ∘ Fin.revPerm))
      hright)

/-- Replacing a vertex by a gadget with the same ordered tensor preserves
every external value. The gadget boundary is read in reverse order. -/
theorem evaluate_denote_insertOrientedDependent_eq_of_realizesSignature
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) →
          Domain domainCardinality,
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) =
          decodeSignature
            (input.host.shape.arity input.removed)
            (input.host.signatureCode input.removed) ports)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      (input.host.denote input.hostWellFormed
        decodeSignature).evaluate
          (assignment ∘
            (finCongr
              (insertOrientedDependent_boundaryCount input)).symm) := by
  let outer : Fin input.host.shape.boundaryCount →
      Domain domainCardinality :=
    assignment ∘
      (finCongr
        (insertOrientedDependent_boundaryCount input)).symm
  rw [evaluate_denote_insertOrientedDependent_contraction]
  have hsum := ShapeCode.evaluate_eq_sum_denote_exciseVertex
    input.host.shape input.hostWellFormed
    (fun vertex =>
      decodeSignature
        (input.host.shape.arity vertex)
        (input.host.signatureCode vertex))
    input.removed outer
  calc
    (∑ ports : Fin (input.host.shape.arity input.removed) →
        Domain domainCardinality,
      ((exciseDependent input.hostExcision).denote
        (exciseDependent_wellFormed input.hostExcision)
        decodeSignature).evaluate (Fin.append outer ports) *
      (input.gadget.denote input.gadgetWellFormed
        decodeSignature).evaluate
          ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm)) =
        ∑ ports : Fin (input.host.shape.arity input.removed) →
            Domain domainCardinality,
          decodeSignature
            (input.host.shape.arity input.removed)
            (input.host.signatureCode input.removed) ports *
          ((exciseDependent input.hostExcision).denote
            (exciseDependent_wellFormed input.hostExcision)
            decodeSignature).evaluate (Fin.append outer ports) := by
              apply Finset.sum_congr rfl
              intro ports _hports
              rw [hrealizes ports]
              exact mul_comm _ _
    _ = (input.host.denote input.hostWellFormed
          decodeSignature).evaluate outer := hsum.symm

/-- A gadget realizing a scalar multiple of the removed vertex tensor
scales the complete host tensor by that scalar. -/
theorem evaluate_denote_insertOrientedDependent_eq_mul_of_realizesSignature
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (scalar : R)
    (hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) →
          Domain domainCardinality,
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) =
          scalar *
            decodeSignature
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports)
    (assignment :
      Fin (insertOrientedDependent input).shape.boundaryCount →
        Domain domainCardinality) :
    ((insertOrientedDependent input).denote
      (insertOrientedDependent_wellFormed input)
      decodeSignature).evaluate assignment =
      scalar *
        (input.host.denote input.hostWellFormed
          decodeSignature).evaluate
            (assignment ∘
              (finCongr
                (insertOrientedDependent_boundaryCount input)).symm) := by
  let outer : Fin input.host.shape.boundaryCount →
      Domain domainCardinality :=
    assignment ∘
      (finCongr
        (insertOrientedDependent_boundaryCount input)).symm
  rw [evaluate_denote_insertOrientedDependent_contraction]
  have hsum := ShapeCode.evaluate_eq_sum_denote_exciseVertex
    input.host.shape input.hostWellFormed
    (fun vertex =>
      decodeSignature
        (input.host.shape.arity vertex)
        (input.host.signatureCode vertex))
    input.removed outer
  calc
    (∑ ports : Fin (input.host.shape.arity input.removed) →
        Domain domainCardinality,
      ((exciseDependent input.hostExcision).denote
        (exciseDependent_wellFormed input.hostExcision)
        decodeSignature).evaluate (Fin.append outer ports) *
      (input.gadget.denote input.gadgetWellFormed
        decodeSignature).evaluate
          ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm)) =
        ∑ ports : Fin (input.host.shape.arity input.removed) →
            Domain domainCardinality,
          scalar *
            (decodeSignature
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports *
              ((exciseDependent input.hostExcision).denote
                (exciseDependent_wellFormed input.hostExcision)
                decodeSignature).evaluate (Fin.append outer ports)) := by
              apply Finset.sum_congr rfl
              intro ports _hports
              rw [hrealizes ports]
              ac_rfl
    _ = scalar *
          ∑ ports : Fin (input.host.shape.arity input.removed) →
              Domain domainCardinality,
            decodeSignature
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports *
            ((exciseDependent input.hostExcision).denote
              (exciseDependent_wellFormed input.hostExcision)
              decodeSignature).evaluate (Fin.append outer ports) := by
                rw [Finset.mul_sum]
    _ = scalar *
          (input.host.denote input.hostWellFormed
            decodeSignature).evaluate outer :=
        congrArg (scalar * ·) hsum.symm

end Undec.Core.Holant.Diagram.LabelledCode
