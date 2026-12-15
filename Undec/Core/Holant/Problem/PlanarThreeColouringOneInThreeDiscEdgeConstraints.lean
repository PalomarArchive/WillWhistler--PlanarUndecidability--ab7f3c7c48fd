module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscPhysicalEdges

/-!
# Exact forward edge constraints of a physical clause disc

The three predicates refer to source host ports, original cell core
edges, and the three genuinely rewired edges. The structural theorem
below derives all three from the complete official output pairing.
The edge-exhaustion converse uses the explicit no-self-loop host
incidence resource. The resulting count equation refers to the
official output map and makes no frame-synchronization assumption.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram
open scoped BigOperators Classical

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

/-- The three-ended incidence premise is exactly the no-self-edge
resource already used by the free-circle theorem for this same
substitution. Parallel edges to other vertices remain allowed. -/
theorem oneInThreeClauseHostPortEnded_iff_noSelf
    (hplane : code.IsPlane) :
    OneInThreeClauseHostPortEnded presentation clause ↔
      ∀ (first second : Fin (presentation.arity clause)),
        presentation.toShapeCode.pairing
          (presentation.toShapeCode.portFlag clause first) ≠
        presentation.toShapeCode.portFlag clause second := by
  let host := presentation.toShapeCode
  let hhost := presentation.toShapeCode_wellFormed hplane.1
  constructor
  · intro hended first second hpair
    obtain ⟨farVertex, hne, farPort, hfar⟩ := hended first
    have hports : host.portFlag farVertex farPort =
        host.portFlag clause second := hfar.symm.trans hpair
    have hattach := congrArg host.attach hports
    have hfarAttach : host.attach (host.portFlag farVertex farPort) =
        Sum.inl farVertex := hhost.attach_portFlag farVertex farPort
    have hclauseAttach : host.attach (host.portFlag clause second) =
        Sum.inl clause := hhost.attach_portFlag clause second
    rw [hfarAttach, hclauseAttach] at hattach
    exact hne (Sum.inl.inj hattach)
  · intro hnoSelf interfacePort
    let mate := host.pairing (host.portFlag clause interfacePort)
    cases hattach : host.attach mate with
    | inl farVertex =>
        obtain ⟨farPort, hfarPort⟩ :=
          hhost.portFlag_complete farVertex mate hattach
        have hne : farVertex ≠ clause := by
          intro heq
          subst farVertex
          exact hnoSelf interfacePort farPort hfarPort.symm
        exact ⟨farVertex, hne, farPort, hfarPort.symm⟩
    | inr boundary =>
        exact (Fin.elim0 boundary)

/-- Every proper colouring of the physical output obeys all
untouched-host, internal-cell, and rewired-cross constraints. -/
theorem oneInThreeDiscPhysical_implies_constraints
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hphysical : ClosedShapeVertexEdgesProper
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      ((oneInThreeDiscVertexBlockEquiv
        presentation hplane clause hdegree).symm
        (hostColour, cellColour))) :
    OneInThreeDiscEdgeConstraints
      presentation clause hdegree hostColour cellColour := by
  refine ⟨?_, ?_, ?_⟩
  · intro first second hfirst hsecond firstPort secondPort hpair
    exact oneInThreeDiscPhysical_hostEdge_ne
      presentation hplane clause hdegree
      hostColour cellColour hphysical
      first second hfirst hsecond firstPort secondPort hpair
  · exact oneInThreeDiscPhysical_cellCoreProper
      presentation hplane clause hdegree
      hostColour cellColour hphysical
  · intro interfacePort hostVertex hne hostPort hpair
    exact oneInThreeDiscPhysical_signalCross_ne
      presentation hplane clause hdegree
      hostColour cellColour hphysical
      interfacePort hostVertex hne hostPort hpair

/-- Under the actual three-ended host-incidence resource, the three
source edge groups are exactly the complete physical output pairing
predicate. This is a statement about every colouring, not merely its
total count. -/
theorem oneInThreeDiscPhysical_iff_constraints
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause) :
    ClosedShapeVertexEdgesProper
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      ((oneInThreeDiscVertexBlockEquiv
        presentation hplane clause hdegree).symm
        (hostColour, cellColour)) ↔
      OneInThreeDiscEdgeConstraints
        presentation clause hdegree hostColour cellColour := by
  constructor
  · exact oneInThreeDiscPhysical_implies_constraints
      presentation hplane clause hdegree hostColour cellColour
  · exact oneInThreeDiscPhysical_of_constraints
      presentation hplane clause hdegree hostColour cellColour
      hhostEnded

/-- The cell colour tables satisfying the explicit untouched-host,
internal-core, and cross-edge constraints over one host table. -/
def OneInThreeDiscConstraintCellFibre
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3) :=
  {cellColour : Fin 11 → Fin 3 //
    OneInThreeDiscEdgeConstraints
      presentation clause hdegree hostColour cellColour}

/-- Count all proper colourings of the official output by the exact
three-group source edge predicate. The change of coordinates and the
edge classification both have factor one. -/
theorem oneInThreeDisc_count_eq_sum_edgeConstraints
    (hpositive : ∀ vertex, 0 < presentation.arity vertex)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause) :
    planarThreeColouringCount
        (oneInThreeClauseDiscInputOfPositiveArity
          presentation hplane clause hdegree hpositive) =
      ∑ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        Nat.card (OneInThreeDiscConstraintCellFibre
          presentation clause hdegree hostColour) := by
  rw [oneInThreeDisc_count_eq_sum_physicalFibres
    presentation hplane clause hdegree hpositive]
  apply Finset.sum_congr rfl
  intro hostColour _
  exact Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.refl (Fin 11 → Fin 3))
      (fun cellColour => oneInThreeDiscPhysical_iff_constraints
        presentation hplane clause hdegree hostColour cellColour
        hhostEnded))

/-- The exact count equation stated with the same no-self-edge
hypothesis as the previously checked no-free-circle result. -/
theorem oneInThreeDisc_count_eq_sum_edgeConstraints_of_noSelf
    (hpositive : ∀ vertex, 0 < presentation.arity vertex)
    (hnoSelf : ∀ (first second : Fin (presentation.arity clause)),
      presentation.toShapeCode.pairing
        (presentation.toShapeCode.portFlag clause first) ≠
      presentation.toShapeCode.portFlag clause second) :
    planarThreeColouringCount
        (oneInThreeClauseDiscInputOfPositiveArity
          presentation hplane clause hdegree hpositive) =
      ∑ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        Nat.card (OneInThreeDiscConstraintCellFibre
          presentation clause hdegree hostColour) :=
  oneInThreeDisc_count_eq_sum_edgeConstraints
    presentation hplane clause hdegree hpositive
    ((oneInThreeClauseHostPortEnded_iff_noSelf
      presentation clause hplane).mpr hnoSelf)

end Undec.Core.Holant.Problem
