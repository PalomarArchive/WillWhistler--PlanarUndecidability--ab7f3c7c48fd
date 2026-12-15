module

public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphComponentParity
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphCutRank

/-!
# Incidence rank for disconnected finite labelled graphs

For any finite multigraph, including loops and isolated vertices, the
mod-two incidence rank is the number of vertices minus the number of
endpoint components. The cut map has the same rank by transposition.
This is the rank input for planar cycle-cut duality without a
connectedness hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Sum a parity vector separately on each endpoint component. -/
def endpointComponentParitySum
    (source target : E → V) :
    (V → ZMod 2) →ₗ[ZMod 2]
      (EndpointComponent source target → ZMod 2) where
  toFun parity component :=
    ∑ vertex ∈ Finset.univ.filter
      (fun vertex => endpointComponent source target vertex = component),
        parity vertex
  map_add' := by
    intro first second
    funext component
    simp [Finset.sum_add_distrib]
  map_smul' := by
    intro scalar parity
    funext component
    simp [Finset.mul_sum]

omit [Fintype E] in
/-- The component-sum map is onto: one chosen vertex in each
component carries its prescribed value. -/
theorem endpointComponentParitySum_surjective
    (source target : E → V) :
    Function.Surjective (endpointComponentParitySum source target) := by
  let component : V → EndpointComponent source target :=
    endpointComponent source target
  let root : EndpointComponent source target → V := Quotient.out
  have hroot (c : EndpointComponent source target) :
      component (root c) = c := Quotient.out_eq c
  intro prescribed
  refine ⟨fun vertex =>
    if vertex = root (component vertex) then prescribed (component vertex)
    else 0, ?_⟩
  funext c
  change (∑ vertex ∈ Finset.univ.filter (fun vertex => component vertex = c),
    if vertex = root (component vertex) then prescribed (component vertex)
      else 0) = prescribed c
  have hsum :
      (∑ vertex ∈ Finset.univ.filter
        (fun vertex => component vertex = c),
        if vertex = root (component vertex) then prescribed (component vertex)
          else 0) =
      ∑ vertex ∈ Finset.univ.filter
        (fun vertex => component vertex = c),
        if vertex = root c then prescribed c else 0 := by
    apply Finset.sum_congr rfl
    intro vertex hvertex
    have heq : component vertex = c := (Finset.mem_filter.mp hvertex).2
    rw [heq]
  rw [hsum]
  have hmem : root c ∈
      Finset.univ.filter (fun vertex => component vertex = c) := by
    simp [hroot]
  simp only [Finset.sum_ite_eq', ite_eq_left hmem]

/-- Componentwise zero sum is exactly the incidence image. -/
theorem edgeParityRange_eq_ker_componentSum
    (source target : E → V) :
    LinearMap.range (edgeParityMap source target) =
      LinearMap.ker (endpointComponentParitySum source target) := by
  ext parity
  rw [mem_edgeParityRange_iff_componentZeroSum]
  change (∀ component : EndpointComponent source target,
      ∑ vertex ∈ Finset.univ.filter
        (fun vertex => endpointComponent source target vertex = component),
          parity vertex = 0) ↔
    endpointComponentParitySum source target parity = 0
  constructor
  · intro h
    funext component
    exact h component
  · intro h component
    exact congrFun h component

/-- The incidence rank plus the component count equals the vertex
count, even for an empty graph. -/
theorem finrank_edgeParityRange_add_componentCount_eq_card
    (source target : E → V) :
    Module.finrank (ZMod 2)
        (LinearMap.range (edgeParityMap source target)) +
      Fintype.card (EndpointComponent source target) =
        Fintype.card V := by
  rw [edgeParityRange_eq_ker_componentSum source target]
  letI : DivisionRing (ZMod 2) := (ZMod.instField 2).toDivisionRing
  letI : AddCommGroup (ZMod 2) := (ZMod.instField 2).toDivisionRing.toAddCommGroup
  letI : Module (ZMod 2) (ZMod 2) :=
    @Semiring.toModule (ZMod 2) (ZMod.instField 2).toDivisionRing.toSemiring
  letI : Module (ZMod 2) (V → ZMod 2) := inferInstance
  letI : Module (ZMod 2) (EndpointComponent source target → ZMod 2) := inferInstance
  have hrange :
      Module.finrank (ZMod 2)
        (LinearMap.range (endpointComponentParitySum source target)) =
          Fintype.card (EndpointComponent source target) := by
    rw [LinearMap.range_eq_top.mpr
      (endpointComponentParitySum_surjective source target)]
    rw [finrank_top, Module.finrank_pi]
  have hnullity :=
    (endpointComponentParitySum source target).finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_pi] at hnullity
  simpa only [add_comm] using hnullity

/-- The cut-space rank has the same component correction term. -/
theorem finrank_endpointCutRange_add_componentCount_eq_card
    (source target : E → V) :
    Module.finrank (ZMod 2)
        (LinearMap.range (endpointCutMap source target)) +
      Fintype.card (EndpointComponent source target) =
        Fintype.card V := by
  rw [finrank_endpointCutRange_eq_incidenceRange]
  exact finrank_edgeParityRange_add_componentCount_eq_card
    source target

end
end Undec.Core.Holant.Algorithm.Pfaffian
