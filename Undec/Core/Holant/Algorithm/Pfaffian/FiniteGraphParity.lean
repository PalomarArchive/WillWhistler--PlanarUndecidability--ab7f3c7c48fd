module

public import Mathlib

/-!
# Parity equations on a finite connected multigraph

An edge contributes to the parity at each of its two endpoints. Loops
contribute twice and hence vanish over `ZMod 2`. If the endpoint relation
connects all vertices, the image of the edge-incidence map is exactly
the vectors whose coordinate sum is zero. This will serve as the finite
linear-algebra part of a Kasteleyn face-orientation construction.

The connection hypothesis is explicit: this module has no claim that
the dual of a particular rotation system is connected.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Matrix
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge gives a generating step between its endpoints. -/
def EndpointStep
    (source target : E → V) (first second : V) : Prop :=
  ∃ row, source row = first ∧ target row = second

/-- The incidence matrix over characteristic two. A loop column is zero. -/
def endpointIncidence
    (source target : E → V) :
    Matrix V E (ZMod 2) :=
  fun vertex row =>
    (if source row = vertex then 1 else 0) +
      (if target row = vertex then 1 else 0)

/-- The edge-toggle linear map, with one parity bit for each vertex. -/
def edgeParityMap
    (source target : E → V) :
    (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  (endpointIncidence source target).mulVecLin

/-- A unit parity vector supported at one vertex. -/
def vertexUnit (vertex : V) : V → ZMod 2 :=
  Pi.single vertex 1

omit [Fintype V] [Fintype E] in
private theorem incidence_col_eq_pair
    (source target : E → V) (row : E) :
    (endpointIncidence source target).col row =
      vertexUnit (source row) + vertexUnit (target row) := by
  ext vertex
  simp [endpointIncidence, vertexUnit, Matrix.col_apply,
    Pi.single_apply, eq_comm]

omit [Fintype V] in
private theorem pair_mem_range
    (source target : E → V) (row : E) :
    vertexUnit (source row) + vertexUnit (target row) ∈
      LinearMap.range (edgeParityMap source target) := by
  rw [← incidence_col_eq_pair source target row]
  rw [edgeParityMap, Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨row, rfl⟩

omit [Fintype V] in
/-- The image contains the pair vector for any two vertices joined by
an endpoint walk. Parallel edge labels and loops are permitted. -/
theorem pair_mem_edgeParityRange_of_connected
    (source target : E → V)
    {first second : V}
    (hwalk : Relation.EqvGen
      (EndpointStep source target) first second) :
    vertexUnit first + vertexUnit second ∈
      LinearMap.range (edgeParityMap source target) := by
  induction hwalk with
  | rel first second hstep =>
      obtain ⟨row, hs, ht⟩ := hstep
      subst first
      subst second
      exact pair_mem_range source target row
  | refl vertex =>
      have hzero : vertexUnit vertex + vertexUnit vertex = 0 := by
        ext other
        exact CharTwo.add_self_eq_zero _
      rw [hzero]
      exact Submodule.zero_mem _
  | symm first second _ ih =>
      simpa only [add_comm] using ih
  | trans first middle last _ _ ih₁ ih₂ =>
      have hsum := Submodule.add_mem
        (LinearMap.range (edgeParityMap source target)) ih₁ ih₂
      have hcancel :
          (vertexUnit first + vertexUnit middle) +
            (vertexUnit middle + vertexUnit last) =
          vertexUnit first + vertexUnit last := by
        ext other
        simp only [Pi.add_apply]
        calc
          (vertexUnit first other + vertexUnit middle other) +
              (vertexUnit middle other + vertexUnit last other) =
            vertexUnit first other +
              (vertexUnit middle other + vertexUnit middle other) +
              vertexUnit last other := by abel
          _ = vertexUnit first other + vertexUnit last other := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      rwa [hcancel] at hsum

private theorem vector_eq_sum_pairs
    (root : V) (parity : V → ZMod 2)
    (hsum : ∑ vertex, parity vertex = 0) :
    parity = ∑ vertex, parity vertex •
      (vertexUnit vertex + vertexUnit root) := by
  have hdelta :
      (∑ vertex, parity vertex • vertexUnit vertex) = parity := by
    ext other
    simp [vertexUnit, Pi.single_apply]
  have hroot :
      (∑ vertex, parity vertex • vertexUnit root) = 0 := by
    rw [← Finset.sum_smul, hsum, zero_smul]
  calc
    parity = ∑ vertex, parity vertex • vertexUnit vertex := hdelta.symm
    _ = ∑ vertex,
        (parity vertex • vertexUnit vertex +
          parity vertex • vertexUnit root) := by
            rw [Finset.sum_add_distrib, hroot, add_zero]
    _ = ∑ vertex,
        parity vertex • (vertexUnit vertex + vertexUnit root) := by
            simp only [smul_add]

/-- Every even-total vertex parity is realized by edge toggles in a
connected finite labelled multigraph. The result is an existence theorem;
an encoded polynomial-time solver is a separate obligation. -/
theorem edgeParityMap_surjective_onto_zeroSum
    (source target : E → V)
    (hconnected : ∀ first second : V,
      Relation.EqvGen (EndpointStep source target) first second)
    (parity : V → ZMod 2)
    (hsum : ∑ vertex, parity vertex = 0) :
    ∃ toggle : E → ZMod 2,
      edgeParityMap source target toggle = parity := by
  by_cases hnonempty : Nonempty V
  · let root : V := Classical.choice hnonempty
    have hmem : parity ∈ LinearMap.range (edgeParityMap source target) := by
      rw [vector_eq_sum_pairs root parity hsum]
      apply Submodule.sum_mem
      intro vertex _
      exact Submodule.smul_mem _ _
        (pair_mem_edgeParityRange_of_connected source target
          (hconnected vertex root))
    exact hmem
  · refine ⟨0, ?_⟩
    funext vertex
    exact False.elim (hnonempty ⟨vertex⟩)

/-- Every edge-toggle output has zero total parity, including in the
presence of loops and parallel edges. -/
theorem edgeParityMap_sum_eq_zero
    (source target : E → V)
    (toggle : E → ZMod 2) :
    ∑ vertex, edgeParityMap source target toggle vertex = 0 := by
  change ∑ vertex, (∑ row,
    (endpointIncidence source target) vertex row * toggle row) = 0
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro row _
  have hcolumn :
      ∑ vertex,
        (endpointIncidence source target) vertex row = 0 := by
    simpa [endpointIncidence, Finset.sum_add_distrib] using
      (CharTwo.add_self_eq_zero (1 : ZMod 2))
  rw [hcolumn, zero_mul]

/-- For a connected multigraph, the incidence image is exactly the
zero-total-parity subspace. -/
theorem mem_edgeParityRange_iff_sum_eq_zero
    (source target : E → V)
    (hconnected : ∀ first second : V,
      Relation.EqvGen (EndpointStep source target) first second)
    (parity : V → ZMod 2) :
    parity ∈ LinearMap.range (edgeParityMap source target) ↔
      ∑ vertex, parity vertex = 0 := by
  constructor
  · rintro ⟨toggle, rfl⟩
    exact edgeParityMap_sum_eq_zero source target toggle
  · intro hsum
    exact edgeParityMap_surjective_onto_zeroSum
      source target hconnected parity hsum

end
end Undec.Core.Holant.Algorithm.Pfaffian
