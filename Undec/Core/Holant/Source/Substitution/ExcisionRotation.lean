module

public import Undec.Core.Holant.Diagram.CodeVertexExcision
public import Undec.Core.Holant.Source.CanonicalRotation
public import Undec.Core.Holant.Source.HalfEdgePairing
public import Undec.Core.Holant.Source.PermutationCycleJoin

/-!
# Canonical rotation under ordered vertex excision

Vertex excision keeps every flag and edge pairing but appends the removed
vertex's ordered ports to the old boundary table.  At the canonical-map
level this concatenates the old boundary predecessor cycle with the removed
vertex predecessor cycle.

When both cycles are nonempty, one displayed swap of their wrap targets
performs that concatenation.  This module proves the exact pointwise
rotation identity.  Numeric face, component, Euler, and genus consequences
belong to later modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Old boundary positions and removed-vertex ports mapped to their old
flags while retaining the block tag. -/
def excisionBoundaryFlagSum
    (code : ShapeCode)
    (removed : Fin code.vertexCount) :
    Fin code.boundaryCount ⊕
        Fin (code.arity removed) →
      Fin code.flagCount
  | Sum.inl boundary =>
      code.boundaryFlag boundary
  | Sum.inr port =>
      code.portFlag removed port

/-- The old-boundary/removed-port flag map is injective. -/
theorem excisionBoundaryFlagSum_injective
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount) :
    Function.Injective
      (excisionBoundaryFlagSum
        code removed) := by
  intro source target hequal
  cases source with
  | inl source =>
      cases target with
      | inl target =>
          apply congrArg Sum.inl
          have hattach :=
            congrArg code.attach hequal
          simp only [
            excisionBoundaryFlagSum
          ] at hattach
          rw [
            hwellFormed.attach_boundaryFlag,
            hwellFormed.attach_boundaryFlag
          ] at hattach
          exact Sum.inr.inj hattach
      | inr target =>
          have hattach :=
            congrArg code.attach hequal
          simp only [
            excisionBoundaryFlagSum
          ] at hattach
          rw [
            hwellFormed.attach_boundaryFlag,
            hwellFormed.attach_portFlag
          ] at hattach
          exact (Sum.inr_ne_inl hattach).elim
  | inr source =>
      cases target with
      | inl target =>
          have hattach :=
            congrArg code.attach hequal
          simp only [
            excisionBoundaryFlagSum
          ] at hattach
          rw [
            hwellFormed.attach_portFlag,
            hwellFormed.attach_boundaryFlag
          ] at hattach
          exact (Sum.inl_ne_inr hattach).elim
      | inr target =>
          apply congrArg Sum.inr
          simp only [
            excisionBoundaryFlagSum
          ] at hequal
          exact
            hwellFormed.portFlag_injective
              removed hequal

/-- The concatenated boundary flag table of the excised shape is exactly
the tagged old-boundary/removed-port map. -/
theorem exciseVertex_boundaryFlagSum
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (position :
      Fin code.boundaryCount ⊕
        Fin (code.arity removed)) :
    (code.exciseVertex
      hwellFormed removed).boundaryFlag
        ((@finSumFinEquiv
          code.boundaryCount
          (code.arity removed))
          position) =
      excisionBoundaryFlagSum
        code removed position := by
  cases position with
  | inl boundary =>
      exact
        Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_boundaryFlag_old
          code hwellFormed removed boundary
  | inr port =>
      exact
        Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_boundaryFlag_port
          code hwellFormed removed port

/-- Swap of the two old wrap-target flags that joins a nonempty old
boundary cycle to the nonempty removed-vertex port cycle. -/
def excisionBoundarySwap
    (code : ShapeCode)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed) :
    Equiv.Perm (Fin code.flagCount) :=
  Equiv.swap
    (code.boundaryFlag
      (Permutation.lastOfPositive
        hboundary))
    (code.portFlag removed
      (Permutation.lastOfPositive
        harity))

/-- On the new concatenated boundary, the wrap-target swap of the two old
predecessor cycles is exactly the excised canonical boundary predecessor. -/
theorem excision_rotation_boundary_of_nonempty
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed)
    (position :
      Fin code.boundaryCount ⊕
        Fin (code.arity removed)) :
    excisionBoundarySwap
        code removed hboundary harity
        (excisionBoundaryFlagSum
          code removed
          ((Equiv.Perm.sumCongr
            (finRotate
              code.boundaryCount).symm
            (finRotate
              (code.arity removed)).symm)
            position)) =
      canonicalRotation
        (code.exciseVertex
          hwellFormed removed)
        (code.exciseVertex_wellFormed
          hwellFormed removed)
        (excisionBoundaryFlagSum
          code removed position) := by
  let boundaryLast :=
    Permutation.lastOfPositive
      hboundary
  let portLast :=
    Permutation.lastOfPositive
      harity
  let oldPredecessor :=
    Equiv.Perm.sumCongr
      (finRotate code.boundaryCount).symm
      (finRotate
        (code.arity removed)).symm
  have hswap
      (point :
        Fin code.boundaryCount ⊕
          Fin (code.arity removed)) :
      excisionBoundarySwap
          code removed hboundary harity
          (excisionBoundaryFlagSum
            code removed point) =
        excisionBoundaryFlagSum
          code removed
          (Equiv.swap
            (Sum.inl boundaryLast)
            (Sum.inr portLast)
            point) := by
    exact
      (excisionBoundaryFlagSum_injective
        code hwellFormed removed).swap_apply
          (Sum.inl boundaryLast)
          (Sum.inr portLast)
          point
  calc
    excisionBoundarySwap
        code removed hboundary harity
        (excisionBoundaryFlagSum
          code removed
          (oldPredecessor position)) =
        excisionBoundaryFlagSum
          code removed
          (Equiv.swap
            (Sum.inl boundaryLast)
            (Sum.inr portLast)
            (oldPredecessor position)) := by
      rw [hswap]
    _ =
        (code.exciseVertex
          hwellFormed removed).boundaryFlag
          ((@finSumFinEquiv
            code.boundaryCount
            (code.arity removed))
            (Equiv.swap
              (Sum.inl boundaryLast)
              (Sum.inr portLast)
              (oldPredecessor position))) := by
      rw [exciseVertex_boundaryFlagSum]
    _ =
        (code.exciseVertex
          hwellFormed removed).boundaryFlag
          ((finRotate
            (code.boundaryCount +
              code.arity removed)).symm
            ((@finSumFinEquiv
              code.boundaryCount
              (code.arity removed))
              position)) := by
      congr 1
      simpa only [
        boundaryLast,
        portLast,
        oldPredecessor,
        Equiv.Perm.mul_apply
      ] using
        Permutation.finSumFinEquiv_swap_sumPredecessor
          code.boundaryCount
          (code.arity removed)
          hboundary harity position
    _ =
        canonicalRotation
          (code.exciseVertex
            hwellFormed removed)
          (code.exciseVertex_wellFormed
            hwellFormed removed)
          ((code.exciseVertex
            hwellFormed removed).boundaryFlag
            ((@finSumFinEquiv
              code.boundaryCount
              (code.arity removed))
              position)) := by
      rw [canonicalRotation_boundary]
    _ =
        canonicalRotation
          (code.exciseVertex
            hwellFormed removed)
          (code.exciseVertex_wellFormed
            hwellFormed removed)
          (excisionBoundaryFlagSum
            code removed position) := by
      rw [exciseVertex_boundaryFlagSum]

/-- The joining swap leaves every predecessor flag at a surviving internal
vertex unchanged, and canonical rotation transports that vertex exactly
through ordered excision. -/
theorem excision_rotation_survivingPort_of_nonempty
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed)
    (vertex :
      Fin
        (code.exciseVertex
          hwellFormed removed).vertexCount)
    (port :
      Fin
        (code.arity
          ((code.survivingVertexEquiv
            removed).symm vertex).val)) :
    excisionBoundarySwap
        code removed hboundary harity
        (canonicalRotation code hwellFormed
          (code.portFlag
            ((code.survivingVertexEquiv
              removed).symm vertex).val
            port)) =
      canonicalRotation
        (code.exciseVertex
          hwellFormed removed)
        (code.exciseVertex_wellFormed
          hwellFormed removed)
        (code.portFlag
          ((code.survivingVertexEquiv
            removed).symm vertex).val
          port) := by
  let oldVertex :=
    ((code.survivingVertexEquiv
      removed).symm vertex).val
  let oldPredecessor :=
    (finRotate
      (code.arity oldVertex)).symm port
  rw [canonicalRotation_port]
  unfold excisionBoundarySwap
  rw [
    Equiv.swap_apply_of_ne_of_ne
      (by
        intro hequal
        have hattach :=
          congrArg code.attach hequal
        rw [
          hwellFormed.attach_portFlag,
          hwellFormed.attach_boundaryFlag
        ] at hattach
        exact Sum.inl_ne_inr hattach)
      (by
        intro hequal
        have hattach :=
          congrArg code.attach hequal
        rw [
          hwellFormed.attach_portFlag,
          hwellFormed.attach_portFlag
        ] at hattach
        have hvertex :
            oldVertex = removed :=
          Sum.inl.inj hattach
        exact
          ((code.survivingVertexEquiv
            removed).symm vertex).prop
            hvertex)
  ]
  have hinput :=
    Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_portFlag
      code hwellFormed removed vertex port
  have hcount :=
    Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_arity
      code hwellFormed removed vertex
  have hpredecessor :
      (finRotate
        ((code.exciseVertex
          hwellFormed removed).arity
          vertex)).symm
          (Fin.cast hcount.symm port) =
        Fin.cast hcount.symm
          ((finRotate
            (code.arity
              ((code.survivingVertexEquiv
                removed).symm vertex).val)).symm
            port) := by
    exact
      Permutation.finRotate_symm_cast
        hcount.symm port
  rw [← hinput, canonicalRotation_port,
    hpredecessor]
  exact
    Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_portFlag
      code hwellFormed removed vertex
      ((finRotate
        (code.arity
          ((code.survivingVertexEquiv
            removed).symm vertex).val)).symm
        port)

/-- With nonempty old boundary and nonzero removed arity, the complete
canonical rotation after excision is one displayed wrap-target swap after
the old canonical rotation. -/
theorem excision_rotation_intertwines_of_nonempty
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed)
    (point : Fin code.flagCount) :
    excisionBoundarySwap
        code removed hboundary harity
        (canonicalRotation
          code hwellFormed point) =
      canonicalRotation
        (code.exciseVertex
          hwellFormed removed)
        (code.exciseVertex_wellFormed
          hwellFormed removed)
        point := by
  let slots :=
    flagSlotEquiv code hwellFormed
  obtain ⟨slot, hslot⟩ :=
    slots.surjective point
  subst point
  cases slot with
  | inl slot =>
      rcases slot with
        ⟨vertex, port⟩
      simp only [
        slots,
        flagSlotEquiv_apply_port
      ]
      by_cases hremoved :
          vertex = removed
      · subst vertex
        rw [canonicalRotation_port]
        change
          excisionBoundarySwap
              code removed hboundary harity
              (excisionBoundaryFlagSum
                code removed
                ((Equiv.Perm.sumCongr
                  (finRotate
                    code.boundaryCount).symm
                  (finRotate
                    (code.arity removed)).symm)
                  (Sum.inr port))) =
            canonicalRotation
              (code.exciseVertex
                hwellFormed removed)
              (code.exciseVertex_wellFormed
                hwellFormed removed)
              (excisionBoundaryFlagSum
                code removed
                (Sum.inr port))
        exact
          excision_rotation_boundary_of_nonempty
            code hwellFormed removed
            hboundary harity
            (Sum.inr port)
      · let survivor :
            { vertex : Fin code.vertexCount //
              vertex ≠ removed } :=
          ⟨vertex, hremoved⟩
        let newVertex :=
          code.survivingVertexEquiv
            removed survivor
        have hinverse :
            (code.survivingVertexEquiv
              removed).symm newVertex =
              survivor := by
          exact
            (code.survivingVertexEquiv
              removed).symm_apply_apply
                survivor
        let expandedPort :
            Fin
              (code.arity
                ((code.survivingVertexEquiv
                  removed).symm newVertex).val) :=
          Fin.cast
            (by
              rw [hinverse])
            port
        have hrotation :=
          excision_rotation_survivingPort_of_nonempty
            code hwellFormed removed
            hboundary harity
            newVertex expandedPort
        have holdVertex :
            ((code.survivingVertexEquiv
              removed).symm newVertex).val =
              vertex := by
          simpa [survivor] using
            congrArg Subtype.val hinverse
        have harityEqual :
            code.arity
                ((code.survivingVertexEquiv
                  removed).symm newVertex).val =
              code.arity vertex :=
          congrArg code.arity holdVertex
        have hport :
            HEq expandedPort port := by
          apply
            (Fin.heq_ext_iff
              harityEqual).mpr
          rfl
        have hslot :
            (⟨
              ((code.survivingVertexEquiv
                removed).symm newVertex).val,
              expandedPort
            ⟩ :
              Sigma fun oldVertex =>
                Fin (code.arity oldVertex)) =
              ⟨vertex, port⟩ := by
          exact
            Sigma.ext
              holdVertex hport
        have hflag :
            code.portFlag
                ((code.survivingVertexEquiv
                  removed).symm newVertex).val
                expandedPort =
              code.portFlag vertex port := by
          exact
            congrArg
              (fun slot :
                  Sigma fun oldVertex =>
                    Fin (code.arity oldVertex) =>
                code.portFlag slot.1 slot.2)
              hslot
        rw [hflag] at hrotation
        exact hrotation
  | inr boundary =>
      simp only [
        slots,
        flagSlotEquiv_apply_boundary
      ]
      rw [canonicalRotation_boundary]
      change
        excisionBoundarySwap
            code removed hboundary harity
            (excisionBoundaryFlagSum
              code removed
              ((Equiv.Perm.sumCongr
                (finRotate
                  code.boundaryCount).symm
                (finRotate
                  (code.arity removed)).symm)
                (Sum.inl boundary))) =
          canonicalRotation
            (code.exciseVertex
              hwellFormed removed)
            (code.exciseVertex_wellFormed
              hwellFormed removed)
            (excisionBoundaryFlagSum
              code removed
              (Sum.inl boundary))
      exact
        excision_rotation_boundary_of_nonempty
          code hwellFormed removed
          hboundary harity
          (Sum.inl boundary)

/-- Dependent-code vertex excision leaves the edge-pairing table
pointwise unchanged. -/
@[simp]
theorem exciseVertex_pairing
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (point : Fin code.flagCount) :
    (code.exciseVertex
      hwellFormed removed).pairing point =
      code.pairing point :=
  rfl

/-- With both concatenated boundary blocks nonempty, the face permutation
after excision is the same displayed wrap-target swap after the old face
permutation. -/
theorem excision_face_intertwines_of_nonempty
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed)
    (point : Fin code.flagCount) :
    (excisionBoundarySwap
        code removed hboundary harity *
      (canonicalRotation code hwellFormed *
        HalfEdge.pairingPermutation
          (code.structuralDiagram hwellFormed)))
        point =
      (canonicalRotation
          (code.exciseVertex
            hwellFormed removed)
          (code.exciseVertex_wellFormed
            hwellFormed removed) *
        HalfEdge.pairingPermutation
          ((code.exciseVertex
            hwellFormed removed).structuralDiagram
            (code.exciseVertex_wellFormed
              hwellFormed removed)))
        point := by
  simp only [Equiv.Perm.mul_apply]
  rw [
    excision_rotation_intertwines_of_nonempty
      code hwellFormed removed
      hboundary harity
  ]
  rfl

/-- The old boundary wrap target and removed-vertex wrap target lie in
different old canonical-rotation cycles.  This is the structural reason
that their swap merges exactly one vertex orbit. -/
theorem excision_boundaryWrap_not_sameRotationCycle
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (hboundary : 0 < code.boundaryCount)
    (harity : 0 < code.arity removed) :
    ¬
      (canonicalRotation
        code hwellFormed).SameCycle
          (code.boundaryFlag
            (Permutation.lastOfPositive
              hboundary))
          (code.portFlag removed
            (Permutation.lastOfPositive
              harity)) := by
  let internalPredecessor :
      Equiv.Perm
        (Sigma fun vertex :
          Fin code.vertexCount =>
            Fin (code.arity vertex)) :=
    Equiv.sigmaCongrRight fun vertex =>
      (finRotate
        (code.arity vertex)).symm
  let boundaryPredecessor :
      Equiv.Perm (Fin code.boundaryCount) :=
    (finRotate code.boundaryCount).symm
  have hslotSeparate :
      ¬
        (slotPredecessor code).SameCycle
          (Sum.inr
            (Permutation.lastOfPositive
              hboundary))
          (Sum.inl
            ⟨removed,
              Permutation.lastOfPositive
                harity⟩) := by
    intro hsame
    have hsame' :
        (Equiv.Perm.sumCongr
          internalPredecessor
          boundaryPredecessor).SameCycle
            (Sum.inr
              (Permutation.lastOfPositive
                hboundary))
            (Sum.inl
              ⟨removed,
                Permutation.lastOfPositive
                  harity⟩) := by
      simpa [
        slotPredecessor,
        internalPredecessor,
        boundaryPredecessor
      ] using hsame
    exact
      (Permutation.not_sameCycle_sumCongr_inl_inr
        internalPredecessor
        boundaryPredecessor
        ⟨removed,
          Permutation.lastOfPositive
            harity⟩
        (Permutation.lastOfPositive
          hboundary))
        hsame'.symm
  intro hsame
  apply hslotSeparate
  exact
    (Permutation.sameCycle_congr
      (flagSlotEquiv code hwellFormed)
      (fun slot => by
        simp [canonicalRotation])
      (Sum.inr
        (Permutation.lastOfPositive
          hboundary))
      (Sum.inl
        ⟨removed,
          Permutation.lastOfPositive
            harity⟩)).mpr
      hsame

end ShapeCode

end Undec.Core.Holant.Source
