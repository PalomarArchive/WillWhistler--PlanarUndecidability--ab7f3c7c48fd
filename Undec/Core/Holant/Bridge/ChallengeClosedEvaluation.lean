module

public import Undec.Core.Holant.Bridge.ChallengeClosedShape
public import Undec.Core.Holant.Diagram.HalfEdge

/-!
# Evaluation of the direct closed shape

The numeric shape reverses each local port table to match the source
rotation convention. Its vertex tensors reverse their inputs again. This
module identifies edge assignments with the compatible flag assignments
used by the half-edge evaluator, including empty edge and domain types.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- A row's tensor on its declared ordered ports. Invalid labels and
arities receive zero, as in the statement's `rowValue`. -/
def rowSignature {K : Type} [Zero K] {d e : ℕ}
    (side : List (Statement.Signature K d)) (row : Row e) :
    Signature K d row.ports.length :=
  fun input =>
    if hlabel : row.label < side.length then
      let sig := side.get ⟨row.label, hlabel⟩
      if harity : row.ports.length = sig.arity then
        sig.table (fun port => input (Fin.cast harity.symm port))
      else 0
    else 0

/-- Local row-tensor evaluation reproduces the statement's row evaluator. -/
theorem rowSignature_edgeAssignment {K : Type} [Zero K] {d e : ℕ}
    (side : List (Statement.Signature K d)) (row : Row e)
    (assignment : Fin e → Fin d) :
    rowSignature side row
        (fun port => assignment (row.ports.get port)) =
      rowValue side assignment row := by
  unfold rowSignature rowValue
  split_ifs <;> rfl

/-- Tensor at a concatenated left/right vertex. Reversing the input
restores the row's declared port order. -/
def closedVertexSignature {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode) :
    (vertex : Fin (code.left.length + code.right.length)) →
      Signature K d (closedVertexArity code vertex) :=
  Fin.addCases
    (fun vertex input =>
      rowSignature palette.left (code.left.get vertex)
        (fun port => input (Fin.cast (by
          simp [closedVertexArity, List.get_eq_getElem]) (Fin.rev port))))
    (fun vertex input =>
      rowSignature palette.right (code.right.get vertex)
        (fun port => input (Fin.cast (by
          simp [closedVertexArity, List.get_eq_getElem]) (Fin.rev port))))

/-- The direct closed shape with the row tensors installed. -/
noncomputable def closedDiagram {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    HalfEdge K d (Fin 0) :=
  (closedShape code hleft hright).denote
    (closedShape_wellFormed code hleft hright)
    (closedVertexSignature palette code)

/-- Expand an edge assignment to both flags of every edge. -/
def closedFlagAssignment (code : RawCode) {d : ℕ}
    (assignment : Fin code.edgeCount → Fin d) :
    Fin (code.edgeCount * 2) → Fin d :=
  fun flag => assignment ((dartEquiv code).symm flag).1

/-- Restrict a flag assignment to the left flag of each edge. -/
def closedEdgeAssignment (code : RawCode) {d : ℕ}
    (flags : Fin (code.edgeCount * 2) → Fin d) :
    Fin code.edgeCount → Fin d :=
  fun edge => flags (dartEquiv code (edge, false))

/-- Edge pairing in the shape is the statement's dart flip. -/
theorem closedShape_pairing_dart (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (dart : Dart code) :
    (closedShape code hleft hright).pairing (dartEquiv code dart) =
      dartEquiv code (flipDart dart) := by
  exact toMapCode_pairing_dart code
    (Equiv.refl (Dart code)) dart

/-- A numeric flag assignment has equal values at the two ends of every
input edge. -/
def ClosedFlagCompatible (code : RawCode) {d : ℕ}
    (flags : Fin (code.edgeCount * 2) → Fin d) : Prop :=
  ∀ dart : Dart code,
    flags (dartEquiv code (flipDart dart)) =
      flags (dartEquiv code dart)

instance instDecidableClosedFlagCompatible (code : RawCode) {d : ℕ}
    (flags : Fin (code.edgeCount * 2) → Fin d) :
    Decidable (ClosedFlagCompatible code flags) := by
  unfold ClosedFlagCompatible
  infer_instance

/-- The half-edge evaluator's compatibility test is precisely equality
across the two flags of every input edge. -/
theorem closedDiagram_compatible_iff {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (flags : Fin (code.edgeCount * 2) → Fin d) :
    (closedDiagram palette code hleft hright).Compatible
        flags (Fin.elim0) ↔
      ClosedFlagCompatible code flags := by
  constructor
  · intro h dart
    have hpair := h.1 (dartEquiv code dart)
    change flags
        ((closedShape code hleft hright).pairing
          (dartEquiv code dart)) = flags (dartEquiv code dart) at hpair
    rw [closedShape_pairing_dart] at hpair
    exact hpair
  · intro h
    constructor
    · intro flag
      obtain ⟨dart, rfl⟩ := (dartEquiv code).surjective flag
      change flags
          ((closedShape code hleft hright).pairing
            (dartEquiv code dart)) = flags (dartEquiv code dart)
      rw [closedShape_pairing_dart]
      exact h dart
    · intro boundary
      exact Fin.elim0 boundary

theorem closedFlagAssignment_compatible (code : RawCode) {d : ℕ}
    (assignment : Fin code.edgeCount → Fin d) :
    ClosedFlagCompatible code
      (closedFlagAssignment code assignment) := by
  intro dart
  rcases dart with ⟨edge, side⟩
  cases side <;>
    simp [closedFlagAssignment, flipDart]

theorem closedEdgeAssignment_closedFlagAssignment
    (code : RawCode) {d : ℕ}
    (assignment : Fin code.edgeCount → Fin d) :
    closedEdgeAssignment code
      (closedFlagAssignment code assignment) = assignment := by
  funext edge
  simp [closedEdgeAssignment, closedFlagAssignment]

theorem closedFlagAssignment_closedEdgeAssignment
    (code : RawCode) {d : ℕ}
    (flags : Fin (code.edgeCount * 2) → Fin d)
    (hcompat : ClosedFlagCompatible code flags) :
    closedFlagAssignment code
      (closedEdgeAssignment code flags) = flags := by
  funext flag
  obtain ⟨⟨edge, side⟩, rfl⟩ := (dartEquiv code).surjective flag
  cases side with
  | false =>
      simp [closedFlagAssignment, closedEdgeAssignment]
  | true =>
      have h := hcompat (edge, false)
      simpa [closedFlagAssignment, closedEdgeAssignment, flipDart] using h.symm

/-- Exact correspondence between input edge assignments and compatible
numeric flag assignments. -/
noncomputable def closedAssignmentEquiv (code : RawCode) (d : ℕ) :
    (Fin code.edgeCount → Fin d) ≃
      {flags : Fin (code.edgeCount * 2) → Fin d //
        ClosedFlagCompatible code flags} where
  toFun assignment :=
    ⟨closedFlagAssignment code assignment,
      closedFlagAssignment_compatible code assignment⟩
  invFun flags := closedEdgeAssignment code flags.1
  left_inv assignment :=
    closedEdgeAssignment_closedFlagAssignment code assignment
  right_inv flags := by
    apply Subtype.ext
    exact closedFlagAssignment_closedEdgeAssignment
      code flags.1 flags.2

/-- Summing a weight over compatible flag assignments is exactly summing
that weight over edge assignments. -/
theorem closedAssignment_sum {R : Type} [AddCommMonoid R]
    (code : RawCode) (d : ℕ)
    (weight : (Fin (code.edgeCount * 2) → Fin d) → R) :
    (∑ flags : Fin (code.edgeCount * 2) → Fin d,
      if ClosedFlagCompatible code flags then weight flags else 0) =
      ∑ assignment : Fin code.edgeCount → Fin d,
        weight (closedFlagAssignment code assignment) := by
  classical
  calc
    _ = ∑ flags ∈ (Finset.univ.filter
          (ClosedFlagCompatible code)), weight flags := by
      rw [Finset.sum_filter]
    _ = ∑ flags :
          {flags : Fin (code.edgeCount * 2) → Fin d //
            ClosedFlagCompatible code flags}, weight flags.1 := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      exact (Fintype.sum_equiv
        (closedAssignmentEquiv code d)
        (fun assignment =>
          weight (closedFlagAssignment code assignment))
        (fun flags => weight flags.1)
        (fun _ => rfl)).symm

/-- A left closed-shape vertex has exactly its statement row weight under
the flag assignment induced by an edge assignment. -/
theorem closedVertexSignature_left_weight
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (assignment : Fin code.edgeCount → Fin d)
    (vertex : Fin code.left.length) :
    closedVertexSignature palette code
        (Fin.castAdd code.right.length vertex)
        (fun port => closedFlagAssignment code assignment
          ((closedShape code hleft hright).portFlag
            (Fin.castAdd code.right.length vertex) port)) =
      rowValue palette.left assignment (code.left.get vertex) := by
  rw [← rowSignature_edgeAssignment]
  simp only [closedVertexSignature, Fin.addCases_left]
  change rowSignature palette.left (code.left.get vertex)
      (fun port => closedFlagAssignment code assignment
        (closedPortFlagEquiv code hleft hright
          ⟨Fin.castAdd code.right.length vertex,
            Fin.cast (by simp [closedVertexArity,
              List.get_eq_getElem]) (Fin.rev port)⟩)) =
    rowSignature palette.left (code.left.get vertex)
      (fun port => assignment ((code.left.get vertex).ports.get port))
  congr 1
  funext port
  rw [closedPortFlagEquiv_left]
  simp [closedFlagAssignment]

/-- The analogous exact row weight on the right side. -/
theorem closedVertexSignature_right_weight
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (assignment : Fin code.edgeCount → Fin d)
    (vertex : Fin code.right.length) :
    closedVertexSignature palette code
        (Fin.natAdd code.left.length vertex)
        (fun port => closedFlagAssignment code assignment
          ((closedShape code hleft hright).portFlag
            (Fin.natAdd code.left.length vertex) port)) =
      rowValue palette.right assignment (code.right.get vertex) := by
  rw [← rowSignature_edgeAssignment]
  simp only [closedVertexSignature, Fin.addCases_right]
  change rowSignature palette.right (code.right.get vertex)
      (fun port => closedFlagAssignment code assignment
        (closedPortFlagEquiv code hleft hright
          ⟨Fin.natAdd code.left.length vertex,
            Fin.cast (by simp [closedVertexArity,
              List.get_eq_getElem]) (Fin.rev port)⟩)) =
    rowSignature palette.right (code.right.get vertex)
      (fun port => assignment ((code.right.get vertex).ports.get port))
  congr 1
  funext port
  rw [closedPortFlagEquiv_right]
  simp [closedFlagAssignment]

/-- Under an edge assignment, the closed half-edge diagram has the same
product of row weights as the statement's Holant summand. -/
theorem closedDiagram_assignmentWeight
    {K : Type} [CommMonoidWithZero K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (assignment : Fin code.edgeCount → Fin d) :
    (closedDiagram palette code hleft hright).assignmentWeight
        (closedFlagAssignment code assignment) =
      (code.left.map (rowValue palette.left assignment)).prod *
        (code.right.map (rowValue palette.right assignment)).prod := by
  change (∏ vertex : Fin (code.left.length + code.right.length),
    closedVertexSignature palette code vertex
      (fun port => closedFlagAssignment code assignment
        ((closedShape code hleft hright).portFlag vertex port))) = _
  rw [Fin.prod_univ_add]
  have hleftProduct :
      (code.left.map (rowValue palette.left assignment)).prod =
        ∏ vertex : Fin code.left.length,
          rowValue palette.left assignment
            (code.left.get vertex) := by
    calc
      _ = ((List.ofFn code.left.get).map
          (rowValue palette.left assignment)).prod := by
          rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn, Fin.prod_ofFn]; rfl
  have hrightProduct :
      (code.right.map (rowValue palette.right assignment)).prod =
        ∏ vertex : Fin code.right.length,
          rowValue palette.right assignment
            (code.right.get vertex) := by
    calc
      _ = ((List.ofFn code.right.get).map
          (rowValue palette.right assignment)).prod := by
          rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn, Fin.prod_ofFn]; rfl
  rw [hleftProduct, hrightProduct]
  congr 1
  · apply Finset.prod_congr rfl
    intro vertex _
    exact closedVertexSignature_left_weight
      palette code hleft hright assignment vertex
  · apply Finset.prod_congr rfl
    intro vertex _
    exact closedVertexSignature_right_weight
      palette code hleft hright assignment vertex

/-- The direct closed numeric diagram evaluates to the statement's exact
Holant value on every unit-incidence code. No planarity assumption is needed
for this finite-sum identity. -/
theorem closedDiagram_evaluate_eq_holant
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedDiagram palette code hleft hright).evaluate (Fin.elim0) =
      holant palette code := by
  classical
  unfold HalfEdge.evaluate
  have hcircles : (closedDiagram palette code hleft hright).circles = 0 := rfl
  rw [hcircles]
  simp only [pow_zero, one_mul]
  change (∑ flags : Fin (code.edgeCount * 2) → Fin d,
    @ite K
      ((closedDiagram palette code hleft hright).Compatible flags Fin.elim0)
      ((closedDiagram palette code hleft hright).instDecidableCompatible
        flags Fin.elim0)
      ((closedDiagram palette code hleft hright).assignmentWeight flags)
      0) = holant palette code
  simp_rw [closedDiagram_compatible_iff palette code hleft hright]
  let weight : (Fin (code.edgeCount * 2) → Fin d) → K :=
    fun flags =>
      (closedDiagram palette code hleft hright).assignmentWeight flags
  calc
    _ = ∑ flags : Fin (code.edgeCount * 2) → Fin d,
          if ClosedFlagCompatible code flags then weight flags else 0 := by
        apply Finset.sum_congr rfl
        intro flags _
        dsimp [weight]
    _ = ∑ assignment : Fin code.edgeCount → Fin d,
          weight (closedFlagAssignment code assignment) :=
      closedAssignment_sum code d weight
    _ = holant palette code := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      exact closedDiagram_assignmentWeight
        palette code hleft hright assignment

end Undec.Core.Holant.Bridge
