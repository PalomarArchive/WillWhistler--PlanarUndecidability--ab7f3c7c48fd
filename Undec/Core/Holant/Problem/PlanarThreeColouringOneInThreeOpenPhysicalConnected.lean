module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenInternalConnected
public import Undec.Core.Holant.Source.CanonicalMapPortConnectivity

/-!
# The open clause cell's physical vertex graph

The checked 11-vertex internal tree is now expressed in the same
ordered-port edge relation used by canonical-map connectedness and
oriented substitution. The three boundary far ends are exhibited as
literal internal ports; the artificial boundary vertex is never used.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source.ShapeCode

/-- The attachment-table graph and the ordered-port physical-edge
graph describe the same internal edges of the open cell. -/
theorem oneInThreeOpenInternalStep_iff_physicalVertexStep
    (first second : Fin 11) :
    OneInThreeOpenInternalStep first second ↔
      PhysicalVertexStep oneInThreeClauseOpenShape first second := by
  constructor
  · rintro ⟨dart, hfirst, hsecond⟩
    obtain ⟨firstPort, hfirstPort⟩ :=
      oneInThreeClauseOpenShape_wellFormed.portFlag_complete
        first dart hfirst
    obtain ⟨secondPort, hsecondPort⟩ :=
      oneInThreeClauseOpenShape_wellFormed.portFlag_complete
        second (oneInThreeClauseOpenShape.pairing dart) hsecond
    exact ⟨firstPort, secondPort, by
      rw [hfirstPort, hsecondPort]⟩
  · rintro ⟨firstPort, secondPort, hpair⟩
    refine ⟨oneInThreeClauseOpenShape.portFlag first firstPort,
      oneInThreeClauseOpenShape_wellFormed.attach_portFlag _ _, ?_⟩
    change oneInThreeClauseOpenShape.attach
        (oneInThreeClauseOpenShape.pairing
          (oneInThreeClauseOpenShape.portFlag first firstPort)) =
      Sum.inl second
    rw [hpair]
    exact oneInThreeClauseOpenShape_wellFormed.attach_portFlag _ _

/-- Every two internal vertices of the actual open cell are joined
by physical paired edges, without the outer boundary vertex. -/
theorem oneInThreeOpenPhysicalVertex_connected
    (first second : Fin 11) :
    Relation.EqvGen
      (PhysicalVertexStep oneInThreeClauseOpenShape) first second := by
  apply Relation.EqvGen.mono (r := OneInThreeOpenInternalStep)
  · intro a b hab
    exact (oneInThreeOpenInternalStep_iff_physicalVertexStep a b).1 hab
  · exact oneInThreeOpenInternal_connected first second

/-- Every internal cell vertex has at least one actual ordered port. -/
theorem oneInThreeClauseOpenShape_arity_positive
    (vertex : Fin oneInThreeClauseOpenShape.vertexCount) :
    0 < oneInThreeClauseOpenShape.arity vertex := by
  fin_cases vertex <;> decide

/-- Each of the three free ends has an explicit internal far port:
port 0 meets `(3,2)`, port 1 meets `(4,1)`, and port 2 meets `(5,1)`. -/
theorem oneInThreeOpen_boundary_far_port
    (boundary : Fin oneInThreeClauseOpenShape.boundaryCount) :
    ∃ (vertex : Fin oneInThreeClauseOpenShape.vertexCount)
      (port : Fin (oneInThreeClauseOpenShape.arity vertex)),
      oneInThreeClauseOpenShape.pairing
          (oneInThreeClauseOpenShape.boundaryFlag boundary) =
        oneInThreeClauseOpenShape.portFlag vertex port := by
  fin_cases boundary
  · exact ⟨(3 : Fin 11), (2 : Fin 3), rfl⟩
  · exact ⟨(4 : Fin 11), (1 : Fin 3), rfl⟩
  · exact ⟨(5 : Fin 11), (1 : Fin 3), rfl⟩

end Undec.Core.Holant.Problem
