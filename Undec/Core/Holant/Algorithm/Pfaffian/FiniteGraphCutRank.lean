module

public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphIncidenceRank

/-!
# Rank of a finite multigraph cut map

The vertex-to-edge cut map is the transpose of the edge-to-vertex
incidence matrix. Matrix rank is unchanged by transpose. Thus a
connected nonempty labelled multigraph has cut-space dimension one
less than its vertex count, including loops and parallel rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Matrix
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A mod-two bit on each vertex induces a cut vector on labelled
edges. This is the transpose of `edgeParityMap`. -/
def endpointCutMap (source target : E → V) :
    (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
  (endpointIncidence source target).transpose.mulVecLin

omit [Fintype E] in
/-- An edge crosses the cut exactly when its endpoint bits differ. -/
theorem endpointCutMap_apply
    (source target : E → V)
    (vertexBit : V → ZMod 2) (row : E) :
    endpointCutMap source target vertexBit row =
      vertexBit (source row) + vertexBit (target row) := by
  change (∑ vertex,
    (endpointIncidence source target) vertex row * vertexBit vertex) = _
  simp only [endpointIncidence, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  simp

/-- The cut and incidence maps have equal rank for every finite
labelled multigraph. -/
theorem finrank_endpointCutRange_eq_incidenceRange
    (source target : E → V) :
    Module.finrank (ZMod 2) (LinearMap.range (endpointCutMap source target)) =
      Module.finrank (ZMod 2)
        (LinearMap.range (edgeParityMap source target)) := by
  change (endpointIncidence source target).transpose.rank =
    (endpointIncidence source target).rank
  exact Matrix.rank_transpose _

/-- A connected nonempty labelled multigraph has cut rank one less
than its vertex count. -/
theorem finrank_endpointCutRange_add_one_eq_card
    (source target : E → V) (root : V)
    (hconnected : ∀ first second : V,
      Relation.EqvGen (EndpointStep source target) first second) :
    Module.finrank (ZMod 2)
        (LinearMap.range (endpointCutMap source target)) + 1 =
      Fintype.card V := by
  rw [finrank_endpointCutRange_eq_incidenceRange]
  exact finrank_edgeParityRange_add_one_eq_card
    source target root hconnected

end
end Undec.Core.Holant.Algorithm.Pfaffian
