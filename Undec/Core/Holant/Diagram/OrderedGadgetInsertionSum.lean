module

public import Undec.Core.Holant.Diagram.OrderedGadgetInsertionDenotation
public import Undec.Core.Holant.Diagram.CodeGlueFoldSum
public import Undec.Core.Holant.Diagram.CodeGlueFoldSumBoundary

/-!
# Finite-sum value of typed vertex insertion

The ordered interface fold in vertex insertion has one summation variable
per port of the removed vertex. This module exposes those variables as a
single finite assignment.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The prepared flat tensor reads its outer and left blocks as the
concatenation of host boundary values and interface values. -/
private theorem preparedMatched_outerLeft {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (outer : Fin host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (host.shape.arity removed) → Domain domainCardinality) :
    let prepared :=
      ShapeCode.prepareSubstitution
        host.shape host.wellFormed removed
        gadget.shape.reverseBoundary
        (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
        gadget.boundaryCount_eq
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (host.shape.arity removed) prepared outer ports) ∘
        Fin.castAdd gadget.shape.boundaryCount =
      Fin.append outer ports := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  funext index
  have hindex :
      (Fin.castAdd gadget.shape.boundaryCount index :
        Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.castAdd (host.shape.arity removed) index) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (host.shape.arity removed) prepared outer ports
        (Fin.castAdd gadget.shape.boundaryCount index) =
      Fin.append outer ports index
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_outerLeft
      (host.shape.arity removed) prepared outer ports) index

/-- The prepared tensor's right block repeats the interface assignment,
before reversing the gadget boundary. -/
private theorem preparedMatched_right {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (outer : Fin host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (host.shape.arity removed) → Domain domainCardinality) :
    let prepared :=
      ShapeCode.prepareSubstitution
        host.shape host.wellFormed removed
        gadget.shape.reverseBoundary
        (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
        gadget.boundaryCount_eq
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (host.shape.arity removed) prepared outer ports) ∘
        Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed) =
      ports ∘ finCongr gadget.boundaryCount_eq := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  funext index
  have hindex :
      (Fin.natAdd
        (host.shape.boundaryCount + host.shape.arity removed)
        index : Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed)
          (finCongr gadget.boundaryCount_eq index)) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (host.shape.arity removed) prepared outer ports
        (Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed)
          index) =
      ports (finCongr gadget.boundaryCount_eq index)
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_rightBlock
      (host.shape.arity removed) prepared outer ports)
    (finCongr gadget.boundaryCount_eq index)

/-- The outer assignment used by the folded interface is the host's
original typed boundary assignment. -/
private theorem insertionOuterAssignment_eq {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    let prepared :=
      ShapeCode.prepareSubstitution
        host.shape host.wellFormed removed
        gadget.shape.reverseBoundary
        (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
        gadget.boundaryCount_eq
    ((assignment ∘
      (host.insertVertex removed gadget).boundaryEquiv) ∘
      (finCongr
        (ShapeCode.InterfaceCode.close_boundaryCount
          (host.shape.arity removed) prepared)).symm) =
        assignment ∘ host.boundaryEquiv := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  funext boundary
  apply congrArg assignment
  apply Fin.ext
  have hleft :=
    (host.insertVertex removed gadget).boundaryEquiv_val
      ((finCongr
        (ShapeCode.InterfaceCode.close_boundaryCount
          (host.shape.arity removed) prepared)).symm boundary)
  have hright := host.boundaryEquiv_val boundary
  have hcast :
      ((finCongr
        (ShapeCode.InterfaceCode.close_boundaryCount
          (host.shape.arity removed) prepared)).symm boundary).val =
        boundary.val := by
    simp [finCongr]
  exact hleft.trans (hcast.trans hright.symm)

/-- Reversing a finite order commutes with transport across an equality
of its lengths. -/
private theorem finCongr_revPerm
    {firstCount secondCount : ℕ}
    (hcount : firstCount = secondCount)
    (index : Fin firstCount) :
    finCongr hcount (Fin.revPerm index) =
      Fin.revPerm (finCongr hcount index) := by
  cases hcount
  rfl

/-- The raw reversed gadget boundary has the expected typed assignment. -/
private theorem gadgetEvaluate_reversed {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    [CommSemiring R]
    (ports : Fin (host.shape.arity removed) → Domain domainCardinality) :
    (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
        ((ports ∘ finCongr gadget.boundaryCount_eq) ∘ Fin.revPerm) =
      gadget.evaluate (ports ∘ Fin.revPerm) := by
  unfold evaluate
  congr 1
  funext index
  have hboundary :
      gadget.boundaryEquiv index =
        finCongr gadget.boundaryCount_eq index := by
    apply Fin.ext
    rw [gadget.boundaryEquiv_val]
    simp [finCongr]
  simp only [Function.comp_apply]
  rw [hboundary, finCongr_revPerm]

/-- The value of typed oriented insertion is one sum over its ordered
interface values, evaluated on the fully signed prepared code. -/
theorem evaluate_insertVertex_eq_sum [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      let prepared :=
        ShapeCode.prepareSubstitution
          host.shape host.wellFormed removed
          gadget.shape.reverseBoundary
          (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
          gadget.boundaryCount_eq
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        (prepared.code.denote prepared.wellFormed
          (ShapeCode.prepareReversedSubstitutionSignature
            host.shape host.wellFormed host.signature removed
            gadget.shape gadget.wellFormed gadget.signature
            gadget.boundaryCount_eq)).evaluate
          (ShapeCode.InterfaceCode.expandFoldAssignment
            (host.shape.arity removed) prepared
            (assignment ∘
              (host.insertVertex removed gadget).boundaryEquiv)
            ports) := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  exact (evaluate_insertVertex host removed gadget assignment).trans
    (ShapeCode.InterfaceCode.contractFoldValue_eq_sum
      (host.shape.arity removed) prepared
      (prepared.code.denote prepared.wellFormed
        (ShapeCode.prepareReversedSubstitutionSignature
          host.shape host.wellFormed host.signature removed
          gadget.shape gadget.wellFormed gadget.signature
          gadget.boundaryCount_eq)).evaluate
      (assignment ∘
        (host.insertVertex removed gadget).boundaryEquiv))

/-- The same sum factors every summand into the excised host tensor and
the reversed gadget tensor. No signature of a surviving vertex is lost. -/
theorem evaluate_insertVertex_eq_sum_factorized
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      let prepared :=
        ShapeCode.prepareSubstitution
          host.shape host.wellFormed removed
          gadget.shape.reverseBoundary
          (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
          gadget.boundaryCount_eq
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        let values :=
          ShapeCode.InterfaceCode.expandFoldAssignment
            (host.shape.arity removed) prepared
            (assignment ∘
              (host.insertVertex removed gadget).boundaryEquiv)
            ports
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (values ∘ Fin.castAdd gadget.shape.boundaryCount) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((values ∘ Fin.natAdd
              (host.shape.boundaryCount + host.shape.arity removed)) ∘
              Fin.revPerm) := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  exact (evaluate_insertVertex_factorized
    host removed gadget assignment).trans
    (ShapeCode.InterfaceCode.contractFoldValue_eq_sum
      (host.shape.arity removed) prepared
      (fun values =>
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (values ∘ Fin.castAdd gadget.shape.boundaryCount) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((values ∘ Fin.natAdd
              (host.shape.boundaryCount + host.shape.arity removed)) ∘
              Fin.revPerm))
      (assignment ∘
        (host.insertVertex removed gadget).boundaryEquiv))

/-- Vertex insertion as a direct sum on the flat outer/left/right boundary.
Each summand reads the same interface assignment in the left and right
blocks of the prepared tensor. -/
theorem evaluate_insertVertex_eq_sum_matched
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      let prepared :=
        ShapeCode.prepareSubstitution
          host.shape host.wellFormed removed
          gadget.shape.reverseBoundary
          (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
          gadget.boundaryCount_eq
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        let outer :=
          (assignment ∘
            (host.insertVertex removed gadget).boundaryEquiv) ∘
            (finCongr
              (ShapeCode.InterfaceCode.close_boundaryCount
                (host.shape.arity removed) prepared)).symm
        let values :=
          ShapeCode.InterfaceCode.matchedInterfaceAssignment
            (host.shape.arity removed) prepared outer ports
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (values ∘ Fin.castAdd gadget.shape.boundaryCount) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((values ∘ Fin.natAdd
              (host.shape.boundaryCount + host.shape.arity removed)) ∘
              Fin.revPerm) := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  exact (evaluate_insertVertex_factorized
    host removed gadget assignment).trans
    (ShapeCode.InterfaceCode.contractFoldValue_eq_sum_matched
      (host.shape.arity removed) prepared
      (fun values =>
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (values ∘ Fin.castAdd gadget.shape.boundaryCount) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((values ∘ Fin.natAdd
              (host.shape.boundaryCount + host.shape.arity removed)) ∘
              Fin.revPerm))
      (assignment ∘
        (host.insertVertex removed gadget).boundaryEquiv))

/-- **Explicit insertion contraction.** Replace a vertex by an open
gadget by summing the excised host tensor against the gadget tensor with
its external order reversed. The formula also covers a nullary vertex
and an empty domain. -/
theorem evaluate_insertVertex_contraction
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (Fin.append (assignment ∘ host.boundaryEquiv) ports) *
          (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
            ((ports ∘ finCongr gadget.boundaryCount_eq) ∘
              Fin.revPerm) := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  have houter :=
    insertionOuterAssignment_eq host removed gadget assignment
  have hleft :=
    preparedMatched_outerLeft host removed gadget
  have hright :=
    preparedMatched_right host removed gadget
  rw [evaluate_insertVertex_eq_sum_matched]
  apply Finset.sum_congr rfl
  intro ports _hports
  change
    ((host.shape.exciseVertex host.wellFormed removed).denote
      (host.shape.exciseVertex_wellFormed host.wellFormed removed)
      (ShapeCode.exciseVertexSignature
        host.shape host.wellFormed host.signature removed)).evaluate
        ((ShapeCode.InterfaceCode.matchedInterfaceAssignment
          (host.shape.arity removed) prepared
          (((assignment ∘
            (host.insertVertex removed gadget).boundaryEquiv) ∘
            (finCongr
              (ShapeCode.InterfaceCode.close_boundaryCount
                (host.shape.arity removed) prepared)).symm))
          ports) ∘ Fin.castAdd gadget.shape.boundaryCount) *
      (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
        (((ShapeCode.InterfaceCode.matchedInterfaceAssignment
          (host.shape.arity removed) prepared
          (((assignment ∘
            (host.insertVertex removed gadget).boundaryEquiv) ∘
            (finCongr
              (ShapeCode.InterfaceCode.close_boundaryCount
                (host.shape.arity removed) prepared)).symm))
          ports) ∘ Fin.natAdd
            (host.shape.boundaryCount + host.shape.arity removed)) ∘
          Fin.revPerm) = _
  rw [houter]
  rw [hleft (assignment ∘ host.boundaryEquiv) ports,
    hright (assignment ∘ host.boundaryEquiv) ports]
  rfl

/-- The ordinary typed tensor formula for oriented insertion: pair each
ordered host port with the reversed gadget port and sum over all common
assignments. -/
theorem evaluate_insertVertex_contraction_typed
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        ((host.shape.exciseVertex host.wellFormed removed).denote
          (host.shape.exciseVertex_wellFormed host.wellFormed removed)
          (ShapeCode.exciseVertexSignature
            host.shape host.wellFormed host.signature removed)).evaluate
            (Fin.append (assignment ∘ host.boundaryEquiv) ports) *
          gadget.evaluate (ports ∘ Fin.revPerm) := by
  rw [evaluate_insertVertex_contraction]
  apply Finset.sum_congr rfl
  intro ports _hports
  exact congrArg
    (fun value : R =>
      ((host.shape.exciseVertex host.wellFormed removed).denote
        (host.shape.exciseVertex_wellFormed host.wellFormed removed)
        (ShapeCode.exciseVertexSignature
          host.shape host.wellFormed host.signature removed)).evaluate
          (Fin.append (assignment ∘ host.boundaryEquiv) ports) *
        value)
    (gadgetEvaluate_reversed host removed gadget ports)

/-- Replacing a vertex by a gadget with the same ordered tensor preserves
the value at every external assignment. The orientation condition is
visible: the gadget's boundary is read in reverse order. -/
theorem evaluate_insertVertex_eq_of_realizesSignature
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (hrealizes :
      ∀ ports : Assignment domainCardinality (host.shape.arity removed),
        gadget.evaluate (ports ∘ Fin.revPerm) =
          host.signature removed ports)
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      host.evaluate assignment := by
  rw [evaluate_insertVertex_contraction_typed,
    host.evaluate_eq_sum_exciseVertex removed assignment]
  apply Finset.sum_congr rfl
  intro ports _hports
  rw [hrealizes ports]
  exact mul_comm _ _

/-- A gadget realizing a scalar multiple of the removed signature scales
the entire open tensor by that scalar. -/
theorem evaluate_insertVertex_eq_mul_of_realizesSignature
    [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (scalar : R)
    (hrealizes :
      ∀ ports : Assignment domainCardinality (host.shape.arity removed),
        gadget.evaluate (ports ∘ Fin.revPerm) =
          scalar * host.signature removed ports)
    (assignment : Fin n → Domain domainCardinality) :
    (host.insertVertex removed gadget).evaluate assignment =
      scalar * host.evaluate assignment := by
  rw [evaluate_insertVertex_contraction_typed]
  simp_rw [hrealizes]
  calc
    (∑ ports : Assignment domainCardinality
        (host.shape.arity removed),
      ((host.shape.exciseVertex host.wellFormed removed).denote
        (host.shape.exciseVertex_wellFormed host.wellFormed removed)
        (ShapeCode.exciseVertexSignature
          host.shape host.wellFormed host.signature removed)).evaluate
          (Fin.append (assignment ∘ host.boundaryEquiv) ports) *
        (scalar * host.signature removed ports)) =
      ∑ ports : Assignment domainCardinality
          (host.shape.arity removed),
        scalar *
          (host.signature removed ports *
            ((host.shape.exciseVertex host.wellFormed removed).denote
              (host.shape.exciseVertex_wellFormed
                host.wellFormed removed)
              (ShapeCode.exciseVertexSignature
                host.shape host.wellFormed host.signature removed)).evaluate
                (Fin.append
                  (assignment ∘ host.boundaryEquiv) ports)) := by
      apply Finset.sum_congr rfl
      intro ports _hports
      ac_rfl
    _ = scalar * host.evaluate assignment := by
      rw [← Finset.mul_sum,
        ← host.evaluate_eq_sum_exciseVertex removed assignment]

end Undec.Core.Holant.Diagram.OrderedGadget
