module

public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertionDependentContraction
public import Undec.Core.Holant.Diagram.OrderedGadgetInsertionSum

/-!
# Decoding a dependent-labelled code as an ordered gadget

The typed gadget algebra carries actual vertex tensors, while the machine
layer carries arity-dependent encoded labels. This bridge decodes the latter
with one arity-indexed interpretation and compares the two insertion laws.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

/-- A well-formed dependent-labelled code as a typed ordered gadget on
its exact numeric boundary. -/
def decodedOrderedGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n) :
    OrderedGadget R domainCardinality code.shape.boundaryCount where
  shape := code.shape
  boundaryCount_eq := rfl
  wellFormed := hwell
  signature := fun vertex =>
    decodeSignature (code.shape.arity vertex)
      (code.signatureCode vertex)

/-- Decoding the vertex labels does not change the open tensor value. -/
theorem evaluate_decodedOrderedGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (assignment : Fin code.shape.boundaryCount → Domain domainCardinality) :
    (decodedOrderedGadgetDependent code hwell decodeSignature).evaluate assignment =
      (code.denote hwell decodeSignature).evaluate assignment := by
  rfl

/-- The selected gadget interpreted at the host vertex's ordered arity. -/
def decodedInsertionGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n) :
    OrderedGadget R domainCardinality
      (input.host.shape.arity input.removed) where
  shape := input.gadget.shape
  boundaryCount_eq := input.interfaceEq
  wellFormed := input.gadgetWellFormed
  signature := fun vertex =>
    decodeSignature (input.gadget.shape.arity vertex)
      (input.gadget.signatureCode vertex)

private theorem finCongr_revPerm
    {firstCount secondCount : ℕ}
    (hcount : firstCount = secondCount)
    (index : Fin firstCount) :
    finCongr hcount (Fin.revPerm index) =
      Fin.revPerm (finCongr hcount index) := by
  cases hcount
  rfl

private theorem castBoundary_eq_finCongr
    {firstCount secondCount : ℕ}
    (hcount : firstCount = secondCount)
    (index : Fin firstCount) :
    (Equiv.cast (congrArg Fin hcount)) index =
      finCongr hcount index := by
  cases hcount
  rfl

/-- Typed insertion and encoded labelled insertion have exactly the same
numeric half-edge shape. -/
theorem decoded_insertVertexDependent_shape
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n) :
    ((decodedOrderedGadgetDependent
        input.host input.hostWellFormed decodeSignature).insertVertex
          input.removed
          (decodedInsertionGadgetDependent input decodeSignature)).shape =
      (insertOrientedDependent input).shape := by
  exact (insertOrientedDependent_shape input).symm

/-- Interpreting the output of the finite labelled insertion constructor
gives the same open tensor as inserting the interpreted ordered gadget.
The boundary cast is the constructor's proved host-boundary equality. -/
theorem evaluate_decoded_insertVertexDependent_eq
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (assignment :
      Fin input.host.shape.boundaryCount → Domain domainCardinality) :
    ((decodedOrderedGadgetDependent
        input.host input.hostWellFormed decodeSignature).insertVertex
          input.removed
          (decodedInsertionGadgetDependent input decodeSignature)).evaluate
        assignment =
      ((insertOrientedDependent input).denote
        (insertOrientedDependent_wellFormed input)
        decodeSignature).evaluate
          (assignment ∘
            finCongr (insertOrientedDependent_boundaryCount input)) := by
  have hhostBoundary :
      assignment ∘
        (decodedOrderedGadgetDependent input.host input.hostWellFormed
          decodeSignature).boundaryEquiv = assignment := by
    rfl
  have houter :
      (assignment ∘
        finCongr (insertOrientedDependent_boundaryCount input)) ∘
        (finCongr (insertOrientedDependent_boundaryCount input)).symm =
      assignment := by
    funext boundary
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have htyped := OrderedGadget.evaluate_insertVertex_contraction_typed
    (decodedOrderedGadgetDependent input.host input.hostWellFormed decodeSignature)
    input.removed (decodedInsertionGadgetDependent input decodeSignature) assignment
  rw [htyped]
  rw [evaluate_denote_insertOrientedDependent_contraction]
  apply Finset.sum_congr rfl
  intro ports _hports
  have hgadget :
      (decodedInsertionGadgetDependent input decodeSignature).evaluate
          (ports ∘ Fin.revPerm) =
        (input.gadget.denote input.gadgetWellFormed
          decodeSignature).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) := by
    unfold OrderedGadget.evaluate decodedInsertionGadgetDependent
    congr 1
    funext boundary
    change ports (Fin.revPerm
      ((decodedInsertionGadgetDependent input decodeSignature).boundaryEquiv
        boundary)) =
      ports (finCongr input.interfaceEq (Fin.revPerm boundary))
    have hboundary :
        (decodedInsertionGadgetDependent input decodeSignature).boundaryEquiv
            boundary =
          finCongr input.interfaceEq boundary := by
      change (Equiv.cast (congrArg Fin input.interfaceEq)) boundary =
        finCongr input.interfaceEq boundary
      exact castBoundary_eq_finCongr input.interfaceEq boundary
    rw [hboundary, finCongr_revPerm]
    rfl
  let hostG := decodedOrderedGadgetDependent input.host input.hostWellFormed
    decodeSignature
  let typedCut :=
    (hostG.shape.exciseVertex hostG.wellFormed input.removed).denote
      (hostG.shape.exciseVertex_wellFormed
        hostG.wellFormed input.removed)
      (ShapeCode.exciseVertexSignature
        hostG.shape hostG.wellFormed hostG.signature input.removed)
  let labelCut :=
    (exciseDependent input.hostExcision).denote
      (exciseDependent_wellFormed input.hostExcision)
      decodeSignature
  have hcut : typedCut.evaluate = labelCut.evaluate := by
    rfl
  have hleft :
      typedCut.evaluate
          (Fin.append (assignment ∘ hostG.boundaryEquiv) ports) =
        labelCut.evaluate
          (Fin.append
            ((assignment ∘
              finCongr (insertOrientedDependent_boundaryCount input)) ∘
              (finCongr
                (insertOrientedDependent_boundaryCount input)).symm)
            ports) := by
    rw [hhostBoundary, hcut]
    exact congrArg
      (fun outer => labelCut.evaluate (Fin.append outer ports))
      houter.symm
  exact congrArg₂ (fun left right : R => left * right)
    hleft hgadget

end Undec.Core.Holant.Diagram.LabelledCode
