module

public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Undec.Core.Holant.Diagram.ClosedMatching
public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.OrientedCyclePairing
public import Mathlib.Data.Fin.Rev

/-!
# A closed numeric shape for a validated bipartite input

The two unit-incidence port tables enumerate the input's darts. Reversing
each local port index turns the statement's successor convention into the
numeric shape's predecessor convention. The actual vertex signatures will
reverse their inputs again, so tensor evaluation keeps the declared row
order.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Arity of each left row, followed by each right row. -/
def closedVertexArity (code : RawCode) :
    Fin (code.left.length + code.right.length) → ℕ :=
  Fin.addCases
    (fun vertex => (code.left.get vertex).ports.length)
    (fun vertex => (code.right.get vertex).ports.length)

/-- Transport a statement row port to its position in the concatenated
numeric vertex family. -/
private def rowPortToShapeBaseEquiv (code : RawCode) :
    RowPort code.left ⊕ RowPort code.right ≃
      (Σ vertex, Fin (closedVertexArity code vertex)) := by
  let join : Fin code.left.length ⊕ Fin code.right.length ≃
      Fin (code.left.length + code.right.length) := finSumFinEquiv
  let left :
      RowPort code.left ≃
        (Σ vertex : Fin code.left.length,
          Fin (closedVertexArity code
            (join (Sum.inl vertex)))) :=
    Equiv.sigmaCongrRight fun vertex =>
      Equiv.cast (congrArg Fin (by
        simp [join, closedVertexArity, List.get_eq_getElem]))
  let right :
      RowPort code.right ≃
        (Σ vertex : Fin code.right.length,
          Fin (closedVertexArity code
            (join (Sum.inr vertex)))) :=
    Equiv.sigmaCongrRight fun vertex =>
      Equiv.cast (congrArg Fin (by
        simp [join, closedVertexArity, List.get_eq_getElem]))
  let distribute := (Equiv.sumSigmaDistrib
    (fun side : Fin code.left.length ⊕ Fin code.right.length =>
      Fin (closedVertexArity code (join side)))).symm
  exact ((Equiv.sumCongr left right).trans distribute).trans
    (Equiv.sigmaCongrLeft
      (β := fun vertex => Fin (closedVertexArity code vertex)) join)

/-- The computable forward row-port numbering. -/
def rowPortToShape (code : RawCode) :
    RowPort code.left ⊕ RowPort code.right →
      (Σ vertex, Fin (closedVertexArity code vertex))
  | Sum.inl ⟨vertex, port⟩ =>
      ⟨Fin.castAdd code.right.length vertex,
        Fin.cast (by simp [closedVertexArity,
          List.get_eq_getElem]) port⟩
  | Sum.inr ⟨vertex, port⟩ =>
      ⟨Fin.natAdd code.left.length vertex,
        Fin.cast (by simp [closedVertexArity,
          List.get_eq_getElem]) port⟩

/-- Distinct ordered row ports have distinct numeric vertex-port slots. -/
theorem rowPortToShape_injective (code : RawCode) :
    Function.Injective (rowPortToShape code) := by
  intro first second heq
  cases first with
  | inl first =>
      rcases first with ⟨firstVertex, firstPort⟩
      cases second with
      | inl second =>
          rcases second with ⟨secondVertex, secondPort⟩
          have hvertex := congrArg Sigma.fst heq
          have hequalVertex : firstVertex = secondVertex :=
            Fin.castAdd_injective _ _ hvertex
          subst secondVertex
          have hvalue :=
            congrArg (fun position :
              (Σ vertex, Fin (closedVertexArity code vertex)) =>
              position.2.val) heq
          have hport : firstPort = secondPort := by
            apply Fin.ext
            simpa [rowPortToShape] using hvalue
          subst secondPort
          rfl
      | inr second =>
          rcases second with ⟨secondVertex, secondPort⟩
          have hvalue := congrArg
            (fun position :
              (Σ vertex, Fin (closedVertexArity code vertex)) =>
              position.1.val) heq
          change firstVertex.val =
            code.left.length + secondVertex.val at hvalue
          exact (by omega)
  | inr first =>
      rcases first with ⟨firstVertex, firstPort⟩
      cases second with
      | inl second =>
          rcases second with ⟨secondVertex, secondPort⟩
          have hvalue := congrArg
            (fun position :
              (Σ vertex, Fin (closedVertexArity code vertex)) =>
              position.1.val) heq
          change code.left.length + firstVertex.val =
            secondVertex.val at hvalue
          exact (by omega)
      | inr second =>
          rcases second with ⟨secondVertex, secondPort⟩
          have hvertex := congrArg Sigma.fst heq
          have hequalVertex : firstVertex = secondVertex :=
            Fin.natAdd_injective _ _ hvertex
          subst secondVertex
          have hvalue :=
            congrArg (fun position :
              (Σ vertex, Fin (closedVertexArity code vertex)) =>
              position.2.val) heq
          have hport : firstPort = secondPort := by
            apply Fin.ext
            simpa [rowPortToShape] using hvalue
          subst secondPort
          rfl

/-- Enumerate both sides' row ports for effective inverse lookup. -/
def sumRowPortCandidates (code : RawCode) :
    List (RowPort code.left ⊕ RowPort code.right) :=
  (rowPortCandidates code.left).map Sum.inl ++
    (rowPortCandidates code.right).map Sum.inr

theorem mem_sumRowPortCandidates (code : RawCode)
    (position : RowPort code.left ⊕ RowPort code.right) :
    position ∈ sumRowPortCandidates code := by
  cases position with
  | inl left =>
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨left, mem_rowPortCandidates code.left left, rfl⟩)
  | inr right =>
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨right, mem_rowPortCandidates code.right right, rfl⟩)

/-- A shape-port equivalence whose inverse searches the explicit row-port
table and whose forward equations expose the two row cases directly. -/
def rowPortToShapeEquiv (code : RawCode) :
    RowPort code.left ⊕ RowPort code.right ≃
      (Σ vertex, Fin (closedVertexArity code vertex)) :=
  listEquivOfBijective (sumRowPortCandidates code)
    (mem_sumRowPortCandidates code) (rowPortToShape code)
    ⟨rowPortToShape_injective code, by
      exact (Finite.injective_iff_surjective_of_equiv
        (rowPortToShapeBaseEquiv code)).mp
          (rowPortToShape_injective code)⟩

theorem rowPortToShapeEquiv_left (code : RawCode)
    (vertex : Fin code.left.length)
    (port : Fin (code.left.get vertex).ports.length) :
    rowPortToShapeEquiv code (Sum.inl ⟨vertex, port⟩) =
      ⟨Fin.castAdd code.right.length vertex,
        Fin.cast (by simp [closedVertexArity,
          List.get_eq_getElem]) port⟩ := rfl

theorem rowPortToShapeEquiv_right (code : RawCode)
    (vertex : Fin code.right.length)
    (port : Fin (code.right.get vertex).ports.length) :
    rowPortToShapeEquiv code (Sum.inr ⟨vertex, port⟩) =
      ⟨Fin.natAdd code.left.length vertex,
        Fin.cast (by simp [closedVertexArity,
          List.get_eq_getElem]) port⟩ := rfl

/-- Identify a concatenated numeric port with its statement row port. -/
def closedRowPortEquiv (code : RawCode) :
    (Σ vertex, Fin (closedVertexArity code vertex)) ≃
      RowPort code.left ⊕ RowPort code.right :=
  (rowPortToShapeEquiv code).symm

theorem closedRowPortEquiv_left (code : RawCode)
    (vertex : Fin code.left.length)
    (port : Fin (code.left.get vertex).ports.length) :
    closedRowPortEquiv code
        ⟨Fin.castAdd code.right.length vertex,
          Fin.cast (by simp [closedVertexArity,
            List.get_eq_getElem]) port⟩ =
      Sum.inl ⟨vertex, port⟩ := by
  apply (rowPortToShapeEquiv code).injective
  simp only [closedRowPortEquiv, Equiv.apply_symm_apply]
  rfl

theorem closedRowPortEquiv_right (code : RawCode)
    (vertex : Fin code.right.length)
    (port : Fin (code.right.get vertex).ports.length) :
    closedRowPortEquiv code
        ⟨Fin.natAdd code.left.length vertex,
          Fin.cast (by simp [closedVertexArity,
            List.get_eq_getElem]) port⟩ =
      Sum.inr ⟨vertex, port⟩ := by
  apply (rowPortToShapeEquiv code).injective
  simp only [closedRowPortEquiv, Equiv.apply_symm_apply]
  rfl

/-- Number all reversed local ports by the statement's rank-preserving
dart numbering. -/
def closedPortFlagEquiv (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (Σ vertex, Fin (closedVertexArity code vertex)) ≃
      Fin (code.edgeCount * 2) :=
  (Equiv.sigmaCongrRight
      (fun _vertex => Fin.revPerm)).trans
    ((closedRowPortEquiv code).trans
      ((portsDartEquiv code hleft hright).trans
        (dartEquiv code)))

/-- On a left row, the closed-shape port order is the reverse of the
statement's port list. -/
theorem closedPortFlagEquiv_left (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.left.length)
    (port : Fin (code.left.get vertex).ports.length) :
    closedPortFlagEquiv code hleft hright
        ⟨Fin.castAdd code.right.length vertex,
          Fin.cast (by simp [closedVertexArity,
            List.get_eq_getElem]) port⟩ =
      dartEquiv code
        ((code.left.get vertex).ports.get (Fin.rev port), false) := by
  simp only [closedPortFlagEquiv, Equiv.trans_apply,
    Equiv.sigmaCongrRight_apply]
  have hlen : (code.left.get vertex).ports.length =
      closedVertexArity code
        (Fin.castAdd code.right.length vertex) := by
    simp [closedVertexArity, List.get_eq_getElem]
  have hrev :
      Fin.revPerm (Fin.cast hlen port) =
        Fin.cast hlen (Fin.rev port) := by
    apply Fin.ext
    simp [Fin.revPerm, Fin.val_rev]
    rw [← hlen]
    simp [List.get_eq_getElem]
  rw [hrev, closedRowPortEquiv_left]
  simp [edgeAt]

/-- The same reversed order on a right row. -/
theorem closedPortFlagEquiv_right (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.right.length)
    (port : Fin (code.right.get vertex).ports.length) :
    closedPortFlagEquiv code hleft hright
        ⟨Fin.natAdd code.left.length vertex,
          Fin.cast (by simp [closedVertexArity,
            List.get_eq_getElem]) port⟩ =
      dartEquiv code
        ((code.right.get vertex).ports.get (Fin.rev port), true) := by
  simp only [closedPortFlagEquiv, Equiv.trans_apply,
    Equiv.sigmaCongrRight_apply]
  have hlen : (code.right.get vertex).ports.length =
      closedVertexArity code
        (Fin.natAdd code.left.length vertex) := by
    simp [closedVertexArity, List.get_eq_getElem]
  have hrev :
      Fin.revPerm (Fin.cast hlen port) =
        Fin.cast hlen (Fin.rev port) := by
    apply Fin.ext
    simp [Fin.revPerm, Fin.val_rev]
    rw [← hlen]
    simp [List.get_eq_getElem]
  rw [hrev, closedRowPortEquiv_right]
  simp [edgeAt]

/-- One closed numeric shape, retaining every row vertex including
isolated nullary rows. -/
def closedShape (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) : ShapeCode :=
  ShapeCode.closedMatching (closedVertexArity code)
    (closedPortFlagEquiv code hleft hright)
    (transportPerm (dartEquiv code) (flipPerm code))

/-- The edge flip supplies the fixed-point-free involution needed by the
closed numeric shape. -/
theorem closedShape_wellFormed (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedShape code hleft hright).WellFormed := by
  have hmap := toMapCode_wellFormed code (Equiv.refl (Dart code))
  exact ShapeCode.closedMatching_wellFormed
    (closedVertexArity code)
    (closedPortFlagEquiv code hleft hright)
    (transportPerm (dartEquiv code) (flipPerm code))
    hmap.2.1 hmap.2.2

/-- The direct closed shape stores four flag-table items per old edge and
one vertex item per input row, before signature payloads and bit widths. -/
theorem closedShape_itemCount (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedShape code hleft hright).itemCount =
      4 * code.edgeCount +
        code.left.length + code.right.length := by
  unfold closedShape
  rw [ShapeCode.closedMatching_itemCount]
  omega

private theorem finRotate_symm_cast_rev {first second : ℕ}
    (hcount : first = second) (port : Fin first) :
    (finRotate second).symm (Fin.cast hcount (Fin.rev port)) =
      Fin.cast hcount (Fin.rev (finRotate first port)) := by
  cases hcount
  exact Permutation.finRotate_symm_apply_rev first port

/-- The closed shape advances through a left row in exactly the
statement's cyclic order, despite its reversed local port table. -/
theorem closedShape_rotation_left (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.left.length)
    (port : Fin (code.left.get vertex).ports.length) :
    Source.canonicalRotation (closedShape code hleft hright)
        (closedShape_wellFormed code hleft hright)
        (dartEquiv code
          ((code.left.get vertex).ports.get port, false)) =
      dartEquiv code
        ((code.left.get vertex).nextPort port, false) := by
  let shape := closedShape code hleft hright
  let shapeVertex : Fin shape.vertexCount :=
    Fin.castAdd code.right.length vertex
  have hcount : (code.left.get vertex).ports.length =
      shape.arity shapeVertex := by
    simp [shape, shapeVertex, closedShape,
      ShapeCode.closedMatching, closedVertexArity,
      List.get_eq_getElem]
  let shapePort : Fin (shape.arity shapeVertex) :=
    Fin.cast hcount (Fin.rev port)
  have hflag : shape.portFlag shapeVertex shapePort =
      dartEquiv code
        ((code.left.get vertex).ports.get port, false) := by
    simpa only [shape, shapeVertex, shapePort,
      closedShape, ShapeCode.closedMatching,
      Fin.rev_rev] using
      closedPortFlagEquiv_left code hleft hright
        vertex (Fin.rev port)
  have hnext : shape.portFlag shapeVertex
        ((finRotate (shape.arity shapeVertex)).symm shapePort) =
      dartEquiv code
        ((code.left.get vertex).nextPort port, false) := by
    rw [show (finRotate (shape.arity shapeVertex)).symm shapePort =
      Fin.cast hcount (Fin.rev
        (finRotate (code.left.get vertex).ports.length port)) from
      finRotate_symm_cast_rev hcount port]
    have hformula := closedPortFlagEquiv_left code hleft hright
      vertex (Fin.rev
        (finRotate (code.left.get vertex).ports.length port))
    have hrow : (code.left.get vertex).nextPort port =
        (code.left.get vertex).ports.get
          (finRotate (code.left.get vertex).ports.length port) := by
      have h := edgeAt_rotateRowPorts code.left
        (⟨vertex, port⟩ : RowPort code.left)
      change (code.left.get vertex).ports.get
        (finRotate (code.left.get vertex).ports.length port) =
          (code.left.get vertex).nextPort port at h
      exact h.symm
    rw [hrow]
    simpa only [shape, shapeVertex, closedShape,
      ShapeCode.closedMatching, Fin.rev_rev] using hformula
  have hrotation := Source.canonicalRotation_port
    shape (closedShape_wellFormed code hleft hright)
    shapeVertex shapePort
  rw [hflag, hnext] at hrotation
  exact hrotation

/-- The analogous rotation law for every right row. -/
theorem closedShape_rotation_right (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (vertex : Fin code.right.length)
    (port : Fin (code.right.get vertex).ports.length) :
    Source.canonicalRotation (closedShape code hleft hright)
        (closedShape_wellFormed code hleft hright)
        (dartEquiv code
          ((code.right.get vertex).ports.get port, true)) =
      dartEquiv code
        ((code.right.get vertex).nextPort port, true) := by
  let shape := closedShape code hleft hright
  let shapeVertex : Fin shape.vertexCount :=
    Fin.natAdd code.left.length vertex
  have hcount : (code.right.get vertex).ports.length =
      shape.arity shapeVertex := by
    simp [shape, shapeVertex, closedShape,
      ShapeCode.closedMatching, closedVertexArity,
      List.get_eq_getElem]
  let shapePort : Fin (shape.arity shapeVertex) :=
    Fin.cast hcount (Fin.rev port)
  have hflag : shape.portFlag shapeVertex shapePort =
      dartEquiv code
        ((code.right.get vertex).ports.get port, true) := by
    simpa only [shape, shapeVertex, shapePort,
      closedShape, ShapeCode.closedMatching,
      Fin.rev_rev] using
      closedPortFlagEquiv_right code hleft hright
        vertex (Fin.rev port)
  have hnext : shape.portFlag shapeVertex
        ((finRotate (shape.arity shapeVertex)).symm shapePort) =
      dartEquiv code
        ((code.right.get vertex).nextPort port, true) := by
    rw [show (finRotate (shape.arity shapeVertex)).symm shapePort =
      Fin.cast hcount (Fin.rev
        (finRotate (code.right.get vertex).ports.length port)) from
      finRotate_symm_cast_rev hcount port]
    have hformula := closedPortFlagEquiv_right code hleft hright
      vertex (Fin.rev
        (finRotate (code.right.get vertex).ports.length port))
    have hrow : (code.right.get vertex).nextPort port =
        (code.right.get vertex).ports.get
          (finRotate (code.right.get vertex).ports.length port) := by
      have h := edgeAt_rotateRowPorts code.right
        (⟨vertex, port⟩ : RowPort code.right)
      change (code.right.get vertex).ports.get
        (finRotate (code.right.get vertex).ports.length port) =
          (code.right.get vertex).nextPort port at h
      exact h.symm
    rw [hrow]
    simpa only [shape, shapeVertex, closedShape,
      ShapeCode.closedMatching, Fin.rev_rev] using hformula
  have hrotation := Source.canonicalRotation_port
    shape (closedShape_wellFormed code hleft hright)
    shapeVertex shapePort
  rw [hflag, hnext] at hrotation
  exact hrotation

/-- The shape's canonical rotation is the statement rotation after the
rank-preserving dart numbering. -/
theorem closedShape_rotation_eq (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    Source.canonicalRotation (closedShape code hleft hright)
        (closedShape_wellFormed code hleft hright) =
      transportPerm (dartEquiv code)
        (canonicalRotation code hleft hright) := by
  apply Equiv.ext
  intro flag
  obtain ⟨dart, rfl⟩ := (dartEquiv code).surjective flag
  obtain ⟨position, hposition⟩ :=
    (portsDartEquiv code hleft hright).surjective dart
  cases position with
  | inl position =>
      rcases position with ⟨vertex, port⟩
      rw [portsDartEquiv_inl] at hposition
      change ((code.left.get vertex).ports.get port, false) = dart at hposition
      subst dart
      rw [closedShape_rotation_left]
      have htransport :
          transportPerm (dartEquiv code)
              (canonicalRotation code hleft hright)
              (dartEquiv code
                ((code.left.get vertex).ports.get port, false)) =
            dartEquiv code
              (canonicalRotation code hleft hright
                ((code.left.get vertex).ports.get port, false)) := by
        unfold transportPerm
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change dartEquiv code ((code.left.get vertex).nextPort port, false) =
        transportPerm (dartEquiv code) (canonicalRotation code hleft hright)
          (dartEquiv code ((code.left.get vertex).ports.get port, false))
      rw [htransport]
      congr 1
      exact ((canonicalRotation_matches code hleft hright).1
        (code.left.get vertex) (List.get_mem code.left vertex) port).symm
  | inr position =>
      rcases position with ⟨vertex, port⟩
      rw [portsDartEquiv_inr] at hposition
      change ((code.right.get vertex).ports.get port, true) = dart at hposition
      subst dart
      rw [closedShape_rotation_right]
      have htransport :
          transportPerm (dartEquiv code)
              (canonicalRotation code hleft hright)
              (dartEquiv code
                ((code.right.get vertex).ports.get port, true)) =
            dartEquiv code
              (canonicalRotation code hleft hright
                ((code.right.get vertex).ports.get port, true)) := by
        unfold transportPerm
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change dartEquiv code ((code.right.get vertex).nextPort port, true) =
        transportPerm (dartEquiv code) (canonicalRotation code hleft hright)
          (dartEquiv code ((code.right.get vertex).ports.get port, true))
      rw [htransport]
      congr 1
      exact ((canonicalRotation_matches code hleft hright).2
        (code.right.get vertex) (List.get_mem code.right vertex) port).symm

/-- The direct closed shape has exactly the combinatorial map used to
interpret the statement's planar rotation system. -/
theorem closedShape_canonicalMap_eq_toMapCode (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    Source.canonicalMap (closedShape code hleft hright)
        (closedShape_wellFormed code hleft hright) =
      toMapCode code (canonicalRotation code hleft hright) := by
  unfold Source.canonicalMap Source.canonicalEmbeddedShapeCode
    Source.EmbeddedShapeCode.toMapCode toMapCode
  congr 1
  exact congrArg DFunLike.coe (closedShape_rotation_eq code hleft hright)

/-- A valid input is plane precisely when its direct closed numeric shape
has a planar canonical map. Isolated nullary rows remain vertices of the
shape even though they contribute no darts to the map. -/
theorem isPlane_iff_closedShape_canonicalMapIsPlanar
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : RawCode) (hwell : code.WellFormed palette) :
    code.IsPlane ↔
      (Source.canonicalMap
        (closedShape code hwell.2.2.1 hwell.2.2.2)
        (closedShape_wellFormed code hwell.2.2.1 hwell.2.2.2)).IsPlanar := by
  rw [closedShape_canonicalMap_eq_toMapCode]
  exact isPlane_iff_canonicalMapIsPlanar_of_wellFormed palette code hwell

end Undec.Core.Holant.Bridge
