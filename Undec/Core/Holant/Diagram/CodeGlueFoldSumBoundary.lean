module

public import Undec.Core.Holant.Diagram.CodeGlueFoldSum

/-!
# Boundary values restored by interface contraction

The finite-sum assignment places one chosen value at both occurrences of
each interface port and retains the supplied values at every outer port.
These lemmas identify the recursive restoration with the flat ordered
outer/left/right boundary layout.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Diagram.HalfEdge
open Undec.Core.Holant.Encoding.FinRemoval

variable {outerBoundaryCount domainCardinality : ℕ}

/-- Restore an assignment with an outer boundary indexed by its declared
`Fin` type rather than by the folded code's propositionally equal count. -/
def expandInterfaceAssignment
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality) :
    Fin input.code.boundaryCount → Domain domainCardinality :=
  expandFoldAssignment interfaceArity input
    (outer ∘ finCongr
      (close_boundaryCount interfaceArity input)) ports

/-- The direct flat assignment reads the outer block and both interface
blocks in their declared order, giving the same value to corresponding
left and right ports. -/
def matchedInterfaceAssignment
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality) :
    Fin input.code.boundaryCount → Domain domainCardinality :=
  fun boundary =>
    match interfaceBoundaryFinEquiv
        outerBoundaryCount interfaceArity
        (finCongr input.boundaryCount_eq boundary) with
    | .inl index => outer index
    | .inr (.inl index) => ports index
    | .inr (.inr index) => ports index

theorem expandInterfaceAssignment_outer
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (boundary : Fin outerBoundaryCount) :
    expandInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (outerBoundaryIndex
          (interfaceArity := interfaceArity) boundary)) =
      outer boundary := by
  induction interfaceArity with
  | zero =>
      simp [expandInterfaceAssignment, expandFoldAssignment,
        outerBoundaryIndex, interfaceBoundaryCount]
      congr 1
  | succ n induction =>
      change
        extendBoundaryAssignment
          input.leftLastIndex input.rightLastIndex
          ((expandFoldAssignment n input.step
            (outer ∘ finCongr
              (close_boundaryCount n input.step))
            (ports ∘ Fin.castSucc)) ∘
            removeTwoEquivOfDistinct
              input.leftLastIndex input.rightLastIndex
              input.leftLastIndex_ne_rightLastIndex)
          (ports (Fin.last n))
          (input.outerStepSurvivor boundary).val =
            outer boundary
      rw [extendBoundaryAssignment_surviving]
      change
        expandFoldAssignment n input.step
          (outer ∘ finCongr
            (close_boundaryCount n input.step))
          (ports ∘ Fin.castSucc)
          (removeTwoEquivOfDistinct
            input.leftLastIndex input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex
            (input.outerStepSurvivor boundary)) =
          outer boundary
      calc
        _ = expandFoldAssignment n input.step
            (outer ∘ finCongr
              (close_boundaryCount n input.step))
            (ports ∘ Fin.castSucc)
            (Fin.cast input.boundaryCount_sub_two_eq.symm
              (outerBoundaryIndex
                (interfaceArity := n) boundary)) := by
          exact congrArg _ (input.removeStep_outer boundary)
        _ = outer boundary :=
          induction input.step (ports ∘ Fin.castSucc)

theorem expandInterfaceAssignment_left
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (port : Fin interfaceArity) :
    expandInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port)) =
      ports port := by
  induction interfaceArity with
  | zero =>
      exact Fin.elim0 port
  | succ n induction =>
      cases port using Fin.lastCases with
      | last =>
          change
            extendBoundaryAssignment
              input.leftLastIndex input.rightLastIndex
              ((expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)) ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex)
              (ports (Fin.last n)) input.leftLastIndex =
                ports (Fin.last n)
          simp
      | cast port =>
          change
            extendBoundaryAssignment
              input.leftLastIndex input.rightLastIndex
              ((expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)) ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex)
              (ports (Fin.last n))
              (input.leftStepSurvivor port).val =
                ports port.castSucc
          rw [extendBoundaryAssignment_surviving]
          change
            expandFoldAssignment n input.step
              (outer ∘ finCongr
                (close_boundaryCount n input.step))
              (ports ∘ Fin.castSucc)
              (removeTwoEquivOfDistinct
                input.leftLastIndex input.rightLastIndex
                input.leftLastIndex_ne_rightLastIndex
                (input.leftStepSurvivor port)) =
              ports port.castSucc
          calc
            _ = expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)
                (Fin.cast input.boundaryCount_sub_two_eq.symm
                  (leftInterfaceIndex
                    (outerBoundaryCount := outerBoundaryCount)
                    port)) := by
              exact congrArg _ (input.removeStep_left port)
            _ = (ports ∘ Fin.castSucc) port :=
              induction input.step
                (ports ∘ Fin.castSucc) port
            _ = ports port.castSucc := rfl

theorem expandInterfaceAssignment_right
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (port : Fin interfaceArity) :
    expandInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port)) =
      ports port := by
  induction interfaceArity with
  | zero =>
      exact Fin.elim0 port
  | succ n induction =>
      cases port using Fin.lastCases with
      | last =>
          change
            extendBoundaryAssignment
              input.leftLastIndex input.rightLastIndex
              ((expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)) ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex)
              (ports (Fin.last n)) input.rightLastIndex =
                ports (Fin.last n)
          simp
      | cast port =>
          change
            extendBoundaryAssignment
              input.leftLastIndex input.rightLastIndex
              ((expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)) ∘
                removeTwoEquivOfDistinct
                  input.leftLastIndex input.rightLastIndex
                  input.leftLastIndex_ne_rightLastIndex)
              (ports (Fin.last n))
              (input.rightStepSurvivor port).val =
                ports port.castSucc
          rw [extendBoundaryAssignment_surviving]
          change
            expandFoldAssignment n input.step
              (outer ∘ finCongr
                (close_boundaryCount n input.step))
              (ports ∘ Fin.castSucc)
              (removeTwoEquivOfDistinct
                input.leftLastIndex input.rightLastIndex
                input.leftLastIndex_ne_rightLastIndex
                (input.rightStepSurvivor port)) =
              ports port.castSucc
          calc
            _ = expandFoldAssignment n input.step
                (outer ∘ finCongr
                  (close_boundaryCount n input.step))
                (ports ∘ Fin.castSucc)
                (Fin.cast input.boundaryCount_sub_two_eq.symm
                  (rightInterfaceIndex
                    (outerBoundaryCount := outerBoundaryCount)
                    port)) := by
              exact congrArg _ (input.removeStep_right port)
            _ = (ports ∘ Fin.castSucc) port :=
              induction input.step
                (ports ∘ Fin.castSucc) port
            _ = ports port.castSucc := rfl

/-- Recursive restoration is exactly the direct assignment on the flat
outer/left/right boundary. -/
theorem expandInterfaceAssignment_eq_matched
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality) :
    expandInterfaceAssignment interfaceArity input outer ports =
      matchedInterfaceAssignment interfaceArity input outer ports := by
  funext boundary
  let flat := finCongr input.boundaryCount_eq boundary
  have hboundary_of_flat
      (index : Fin (interfaceBoundaryCount
        outerBoundaryCount interfaceArity))
      (heq : flat = index) :
      boundary = Fin.cast input.boundaryCount_eq.symm index := by
    apply Fin.ext
    change boundary.val = index.val
    exact congrArg Fin.val heq
  cases hcase : interfaceBoundaryFinEquiv
      outerBoundaryCount interfaceArity flat with
  | inl outerIndex =>
      have hflat :
          flat = outerBoundaryIndex
            (interfaceArity := interfaceArity)
            outerIndex := by
        apply (interfaceBoundaryFinEquiv
          outerBoundaryCount interfaceArity).injective
        exact hcase.trans
          (interfaceBoundaryFinEquiv_outer outerIndex).symm
      rw [hboundary_of_flat _ hflat]
      simp only [expandInterfaceAssignment_outer]
      simp [matchedInterfaceAssignment]
  | inr interface =>
      cases interface with
      | inl leftIndex =>
          have hflat :
              flat = leftInterfaceIndex
                (outerBoundaryCount := outerBoundaryCount)
                leftIndex := by
            apply (interfaceBoundaryFinEquiv
              outerBoundaryCount interfaceArity).injective
            exact hcase.trans
              (interfaceBoundaryFinEquiv_left leftIndex).symm
          rw [hboundary_of_flat _ hflat]
          simp only [expandInterfaceAssignment_left]
          simp [matchedInterfaceAssignment,
            leftInterfaceBoundary]
      | inr rightIndex =>
          have hflat :
              flat = rightInterfaceIndex
                (outerBoundaryCount := outerBoundaryCount)
                rightIndex := by
            apply (interfaceBoundaryFinEquiv
              outerBoundaryCount interfaceArity).injective
            exact hcase.trans
              (interfaceBoundaryFinEquiv_right rightIndex).symm
          rw [hboundary_of_flat _ hflat]
          simp only [expandInterfaceAssignment_right]
          simp [matchedInterfaceAssignment,
            rightInterfaceBoundary]

@[simp]
theorem matchedInterfaceAssignment_outer
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (boundary : Fin outerBoundaryCount) :
    matchedInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (outerBoundaryIndex
          (interfaceArity := interfaceArity) boundary)) =
      outer boundary := by
  rw [← expandInterfaceAssignment_eq_matched]
  exact expandInterfaceAssignment_outer
    interfaceArity input outer ports boundary

@[simp]
theorem matchedInterfaceAssignment_left
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (port : Fin interfaceArity) :
    matchedInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port)) =
      ports port := by
  rw [← expandInterfaceAssignment_eq_matched]
  exact expandInterfaceAssignment_left
    interfaceArity input outer ports port

@[simp]
theorem matchedInterfaceAssignment_right
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality)
    (port : Fin interfaceArity) :
    matchedInterfaceAssignment interfaceArity input outer ports
      (Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port)) =
      ports port := by
  rw [← expandInterfaceAssignment_eq_matched]
  exact expandInterfaceAssignment_right
    interfaceArity input outer ports port

/-- The outer and left blocks of the flat assignment form their ordinary
ordered concatenation. -/
theorem matchedInterfaceAssignment_outerLeft
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality) :
    (fun index : Fin (outerBoundaryCount + interfaceArity) =>
      matchedInterfaceAssignment interfaceArity input outer ports
        (Fin.cast input.boundaryCount_eq.symm
          (Fin.castAdd interfaceArity index))) =
      Fin.append outer ports := by
  funext index
  refine Fin.addCases (fun boundary => ?_)
    (fun port => ?_) index
  · simpa only [Fin.append_left, outerBoundaryIndex] using
      matchedInterfaceAssignment_outer
        interfaceArity input outer ports boundary
  · simpa only [Fin.append_right, leftInterfaceIndex] using
      matchedInterfaceAssignment_left
        interfaceArity input outer ports port

/-- The right block repeats the same ordered interface assignment. -/
theorem matchedInterfaceAssignment_rightBlock
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (outer : Fin outerBoundaryCount → Domain domainCardinality)
    (ports : Fin interfaceArity → Domain domainCardinality) :
    (fun port : Fin interfaceArity =>
      matchedInterfaceAssignment interfaceArity input outer ports
        (Fin.cast input.boundaryCount_eq.symm
          (Fin.natAdd
            (outerBoundaryCount + interfaceArity) port))) =
      ports := by
  funext port
  simpa only [rightInterfaceIndex] using
    matchedInterfaceAssignment_right
      interfaceArity input outer ports port

/-- The recursive contraction has the direct tensor-contraction formula:
sum once over interface values, then evaluate at the flat boundary with
equal values in its left and right blocks. -/
theorem contractFoldValue_eq_sum_matched
    {R : Type*} [AddCommMonoid R]
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (value :
      (Fin input.code.boundaryCount → Domain domainCardinality) → R)
    (outer :
      Fin (close interfaceArity input).code.boundaryCount →
        Domain domainCardinality) :
    contractFoldValue interfaceArity input value outer =
      ∑ ports : Fin interfaceArity → Domain domainCardinality,
        value (matchedInterfaceAssignment interfaceArity input
          (outer ∘ (finCongr
            (close_boundaryCount interfaceArity input)).symm)
          ports) := by
  rw [contractFoldValue_eq_sum]
  apply Finset.sum_congr rfl
  intro ports _hports
  congr 1
  calc
    expandFoldAssignment interfaceArity input outer ports =
        expandInterfaceAssignment interfaceArity input
          (outer ∘ (finCongr
            (close_boundaryCount interfaceArity input)).symm)
          ports := by
      unfold expandInterfaceAssignment
      congr 1
    _ = matchedInterfaceAssignment interfaceArity input
          (outer ∘ (finCongr
            (close_boundaryCount interfaceArity input)).symm)
          ports :=
      expandInterfaceAssignment_eq_matched
        interfaceArity input _ ports

/-- The denotation of the closed code is the direct contraction of its
original open tensor over equal left and right interface values. -/
theorem evaluate_close_eq_sum_matched
    {R : Type*} [CommSemiring R]
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex))
    (outer :
      Fin (close interfaceArity input).code.boundaryCount →
        Domain domainCardinality) :
    ((close interfaceArity input).code.denote
      (close interfaceArity input).wellFormed
      (closeSignature interfaceArity input signature)).evaluate outer =
      ∑ ports : Fin interfaceArity → Domain domainCardinality,
        (input.code.denote input.wellFormed signature).evaluate
          (matchedInterfaceAssignment interfaceArity input
            (outer ∘ (finCongr
              (close_boundaryCount interfaceArity input)).symm)
            ports) := by
  exact (evaluate_close interfaceArity input signature outer).trans
    (contractFoldValue_eq_sum_matched interfaceArity input
      (input.code.denote input.wellFormed signature).evaluate outer)

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
