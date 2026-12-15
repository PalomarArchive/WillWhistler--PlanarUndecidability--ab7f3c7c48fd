module

public import Undec.Core.Holant.Diagram.CodeGlueFold
public import Undec.Core.Holant.Diagram.CodeGlueBipartite

/-!
# Two-colour preservation through complete interface gluing

An interface boundary table records the colour of the vertex at the far
end of each exposed wire. Opposite colours at corresponding left and right
ports certify every pair glue in the canonical fold. The fold's index
lemmas identify exactly which colours survive each step.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Encoding.FinRemoval

/-- Corresponding interface legs have opposite vertex-end colours. -/
def BoundaryColoursOpposite
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (boundaryColour : Fin input.code.boundaryCount → Bool) : Prop :=
  ∀ port : Fin interfaceArity,
    boundaryColour
        (Fin.cast input.boundaryCount_eq.symm
          (leftInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port)) ≠
      boundaryColour
        (Fin.cast input.boundaryCount_eq.symm
          (rightInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port))

/-- The boundary-colour table after one canonical interface pair glue. -/
def stepBoundaryColour
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundaryColour : Fin input.code.boundaryCount → Bool) :
    Fin input.step.code.boundaryCount → Bool :=
  fun boundary => boundaryColour
    ((removeTwoEquivOfDistinct
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm boundary).val

/-- Every outer boundary keeps the colour of its original far end. -/
theorem stepBoundaryColour_outer
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (boundary : Fin outerBoundaryCount) :
    stepBoundaryColour input boundaryColour
        (Fin.cast input.step.boundaryCount_eq.symm
          (outerBoundaryIndex
            (interfaceArity := n) boundary)) =
      boundaryColour
        (Fin.cast input.boundaryCount_eq.symm
          (outerBoundaryIndex
            (interfaceArity := n + 1) boundary)) := by
  unfold stepBoundaryColour
  have hremove := input.removeStep_outer boundary
  have hcast :
      Fin.cast input.step.boundaryCount_eq.symm
          (outerBoundaryIndex
            (interfaceArity := n) boundary) =
        Fin.cast input.boundaryCount_sub_two_eq.symm
          (outerBoundaryIndex
            (interfaceArity := n) boundary) := by
    apply Fin.ext
    rfl
  rw [hcast, ← hremove]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- A surviving left-interface colour is the colour of the same old port. -/
theorem stepBoundaryColour_left
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (port : Fin n) :
    stepBoundaryColour input boundaryColour
        (Fin.cast input.step.boundaryCount_eq.symm
          (leftInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port)) =
      boundaryColour
        (Fin.cast input.boundaryCount_eq.symm
          (leftInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port.castSucc)) := by
  unfold stepBoundaryColour
  have hremove := input.removeStep_left port
  have hcast :
      Fin.cast input.step.boundaryCount_eq.symm
          (leftInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port) =
        Fin.cast input.boundaryCount_sub_two_eq.symm
          (leftInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port) := by
    apply Fin.ext
    rfl
  rw [hcast]
  rw [← hremove]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- A surviving right-interface colour is the colour of the same old port. -/
theorem stepBoundaryColour_right
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (port : Fin n) :
    stepBoundaryColour input boundaryColour
        (Fin.cast input.step.boundaryCount_eq.symm
          (rightInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port)) =
      boundaryColour
        (Fin.cast input.boundaryCount_eq.symm
          (rightInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port.castSucc)) := by
  unfold stepBoundaryColour
  have hremove := input.removeStep_right port
  have hcast :
      Fin.cast input.step.boundaryCount_eq.symm
          (rightInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port) =
        Fin.cast input.boundaryCount_sub_two_eq.symm
          (rightInterfaceIndex
            (outerBoundaryCount := outerBoundaryCount) port) := by
    apply Fin.ext
    rfl
  rw [hcast]
  rw [← hremove]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The shortened interface still pairs opposite colours. -/
theorem BoundaryColoursOpposite.step
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (hopposite : input.BoundaryColoursOpposite boundaryColour) :
    input.step.BoundaryColoursOpposite
      (stepBoundaryColour input boundaryColour) := by
  intro port
  rw [stepBoundaryColour_left, stepBoundaryColour_right]
  exact hopposite port.castSucc

/-- The complete colour certificate for one interface layout. -/
def BipartiteBoundaryCertificate
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (colour : Fin input.code.vertexCount → Bool)
    (boundaryColour : Fin input.code.boundaryCount → Bool) : Prop :=
  input.code.IsBipartite colour ∧
    (∀ boundary, input.code.BoundaryEndColour colour
      boundary (boundaryColour boundary)) ∧
    input.BoundaryColoursOpposite boundaryColour

/-- One certified interface step preserves all three colour conditions. -/
theorem BipartiteBoundaryCertificate.step
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (colour : Fin input.code.vertexCount → Bool)
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (hcertificate : input.BipartiteBoundaryCertificate
      colour boundaryColour) :
    input.step.BipartiteBoundaryCertificate
      colour (stepBoundaryColour input boundaryColour) := by
  rcases hcertificate with ⟨hcolour, hboundary, hopposite⟩
  have hselected := hopposite (Fin.last n)
  have hleft :
      input.code.BoundaryEndColour colour input.leftLastIndex
        (boundaryColour input.leftLastIndex) := hboundary _
  have hright :
      input.code.BoundaryEndColour colour input.rightLastIndex
        (boundaryColour input.rightLastIndex) := hboundary _
  have hselected' :
      boundaryColour input.leftLastIndex ≠
        boundaryColour input.rightLastIndex := by
    simpa [leftLastIndex, rightLastIndex] using hselected
  constructor
  · exact input.code.gluePair_isBipartite input.wellFormed colour
      hcolour input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex
      _ _ hleft hright hselected'
  constructor
  · intro boundary
    exact input.code.gluePair_boundaryEndColour_surviving
      input.wellFormed colour
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex
      (boundaryColour input.leftLastIndex)
      (stepBoundaryColour input boundaryColour boundary)
      hleft
      boundary
      (hboundary _)
  · exact hopposite.step input boundaryColour

/-- Closing every opposite-colour interface pair leaves a bipartite
numeric diagram. The vertex cast is the same one used by dependent
labelled interface gluing. -/
theorem BipartiteBoundaryCertificate.glueInterface
    {outerBoundaryCount : ℕ} (interfaceArity : ℕ) :
    ∀ (input : InterfaceCode outerBoundaryCount interfaceArity)
      (colour : Fin input.code.vertexCount → Bool)
      (boundaryColour : Fin input.code.boundaryCount → Bool),
      input.BipartiteBoundaryCertificate colour boundaryColour →
      input.glueInterface.IsBipartite
        (fun vertex => colour
          (Fin.cast input.glueInterface_vertexCount vertex)) := by
  induction interfaceArity with
  | zero =>
      intro input colour boundaryColour hcertificate
      change input.code.IsBipartite
        (fun vertex => colour
          (Fin.cast input.glueInterface_vertexCount vertex))
      have hcolour :
          (fun vertex : Fin input.code.vertexCount =>
            colour (Fin.cast input.glueInterface_vertexCount vertex)) =
            colour := by
        funext vertex
        congr 1
      rw [hcolour]
      exact hcertificate.1
  | succ n ih =>
      intro input colour boundaryColour hcertificate
      have hstep := hcertificate.step input colour boundaryColour
      have hclosed := ih input.step colour
        (stepBoundaryColour input boundaryColour) hstep
      change input.step.glueInterface.IsBipartite
        (fun vertex => colour
          (Fin.cast input.glueInterface_vertexCount vertex))
      have hcolour :
          (fun vertex : Fin input.step.glueInterface.vertexCount =>
            colour (Fin.cast input.glueInterface_vertexCount vertex)) =
          (fun vertex =>
            colour (Fin.cast input.step.glueInterface_vertexCount vertex)) := by
        funext vertex
        congr 1
      rw [hcolour]
      exact hclosed

/-- Every outer boundary keeps its certified far-end colour throughout
the complete interface fold. -/
theorem BipartiteBoundaryCertificate.glueInterface_outer
    {outerBoundaryCount : ℕ} (interfaceArity : ℕ) :
    ∀ (input : InterfaceCode outerBoundaryCount interfaceArity)
      (colour : Fin input.code.vertexCount → Bool)
      (boundaryColour : Fin input.code.boundaryCount → Bool),
      input.BipartiteBoundaryCertificate colour boundaryColour →
      ∀ boundary : Fin outerBoundaryCount,
        input.glueInterface.BoundaryEndColour
          (fun vertex => colour
            (Fin.cast input.glueInterface_vertexCount vertex))
          (Fin.cast input.glueInterface_boundaryCount.symm boundary)
          (boundaryColour
            (Fin.cast input.boundaryCount_eq.symm
              (outerBoundaryIndex
                (interfaceArity := interfaceArity) boundary))) := by
  induction interfaceArity with
  | zero =>
      intro input colour boundaryColour hcertificate boundary
      change input.code.BoundaryEndColour
        (fun vertex => colour
          (Fin.cast input.glueInterface_vertexCount vertex))
        (Fin.cast input.glueInterface_boundaryCount.symm boundary)
        (boundaryColour
          (Fin.cast input.boundaryCount_eq.symm
            (outerBoundaryIndex
              (interfaceArity := 0) boundary)))
      have hcolour :
          (fun vertex : Fin input.code.vertexCount =>
            colour (Fin.cast input.glueInterface_vertexCount vertex)) =
            colour := by
        funext vertex
        congr 1
      have hindex :
          Fin.cast input.glueInterface_boundaryCount.symm boundary =
            Fin.cast input.boundaryCount_eq.symm
              (outerBoundaryIndex
                (interfaceArity := 0) boundary) := by
        apply Fin.ext
        rfl
      rw [hcolour]
      convert hcertificate.2.1 _ using 1
      exact congrArg boundaryColour hindex.symm
  | succ n ih =>
      intro input colour boundaryColour hcertificate boundary
      have hstep := hcertificate.step input colour boundaryColour
      have hclosed := ih input.step colour
        (stepBoundaryColour input boundaryColour) hstep boundary
      rw [stepBoundaryColour_outer] at hclosed
      change input.step.glueInterface.BoundaryEndColour
        (fun vertex => colour
          (Fin.cast input.glueInterface_vertexCount vertex))
        (Fin.cast input.glueInterface_boundaryCount.symm boundary)
        (boundaryColour
          (Fin.cast input.boundaryCount_eq.symm
            (outerBoundaryIndex
              (interfaceArity := n + 1) boundary)))
      have hcolour :
          (fun vertex : Fin input.step.glueInterface.vertexCount =>
            colour (Fin.cast input.glueInterface_vertexCount vertex)) =
          (fun vertex =>
            colour (Fin.cast input.step.glueInterface_vertexCount vertex)) := by
        funext vertex
        congr 1
      convert hclosed using 1
      · exact hcolour.symm

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
