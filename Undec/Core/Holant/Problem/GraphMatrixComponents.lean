module

public import Undec.Core.Holant.Problem.GraphMatrixCSP
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.OfFn

/-!
# Disjoint graph components for a fixed matrix

The graph-matrix input retains isolated vertices. A disjoint union of
ordered edge lists has independent vertex assignments, so its exact
partition function is the product of the two component values. This is
the elementary component law used before any graph-matrix pinning or
component extraction reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.GraphMatrix

open scoped BigOperators

universe u

/-- Concatenate two graph edge lists after embedding their vertex sets
as the first and second blocks of `Fin (n + m)`. -/
def disjointEdges {n m : ℕ}
    (left : List (Fin n × Fin n)) (right : List (Fin m × Fin m)) :
    List (Fin (n + m) × Fin (n + m)) :=
  (left.map fun edge =>
    (Fin.castAdd m edge.1, Fin.castAdd m edge.2)) ++
  (right.map fun edge =>
    (Fin.natAdd n edge.1, Fin.natAdd n edge.2))

/-- Split a colouring of a numbered disjoint union into its two
independent colourings. -/
def splitAssignment (n m d : ℕ) :
    (Fin (n + m) → Fin d) ≃
      (Fin n → Fin d) × (Fin m → Fin d) :=
  (Equiv.piCongrLeft (fun _ : Fin (n + m) => Fin d)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) (Fin d))

@[simp] theorem splitAssignment_left {n m d : ℕ}
    (assignment : Fin (n + m) → Fin d) (i : Fin n) :
    (splitAssignment n m d assignment).1 i =
      assignment (Fin.castAdd m i) := by
  simp [splitAssignment, finSumFinEquiv_apply_left]

@[simp] theorem splitAssignment_right {n m d : ℕ}
    (assignment : Fin (n + m) → Fin d) (i : Fin m) :
    (splitAssignment n m d assignment).2 i =
      assignment (Fin.natAdd n i) := by
  simp [splitAssignment, finSumFinEquiv_apply_right]

/-- Product of the matrix weights attached to an ordered edge list. -/
def edgeWeight {R : Type u} [CommMonoid R] {n d : ℕ}
    (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d) : R :=
  (edges.map fun edge =>
    M (assignment edge.1) (assignment edge.2)).prod

/-- The public graph-matrix value can be written with an ordinary list
product, exposing concatenation of disjoint edge lists. -/
theorem value_ofEdges_eq_list {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n edges) =
      ∑ assignment : Fin n → Fin d,
        edgeWeight M edges assignment := by
  rw [value_ofEdges]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [edgeWeight, ← Fin.prod_ofFn]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map edges
      (fun edge => M (assignment edge.1) (assignment edge.2)))

/-- The two edge blocks of a disjoint union contribute independent
products for any combined vertex assignment. -/
theorem edgeWeight_disjointEdges {R : Type u} [CommMonoid R]
    {n m d : ℕ} (M : Fin d → Fin d → R)
    (left : List (Fin n × Fin n))
    (right : List (Fin m × Fin m))
    (assignment : Fin (n + m) → Fin d) :
    edgeWeight M (disjointEdges left right) assignment =
      edgeWeight M left
          (fun i => assignment (Fin.castAdd m i)) *
        edgeWeight M right
          (fun i => assignment (Fin.natAdd n i)) := by
  simp [edgeWeight, disjointEdges, List.map_append,
    List.map_map, List.prod_append, Function.comp_def]

/-- Graph-matrix partition functions multiply on disjoint unions, even
with isolated vertices, loops and repeated edge occurrences. -/
theorem value_disjointEdges {R : Type u} [CommSemiring R]
    {n m d : ℕ} (M : Fin d → Fin d → R)
    (left : List (Fin n × Fin n))
    (right : List (Fin m × Fin m)) :
    value M (ofEdges (n + m) (disjointEdges left right)) =
      value M (ofEdges n left) * value M (ofEdges m right) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list,
    value_ofEdges_eq_list]
  let e := splitAssignment n m d
  calc
    (∑ assignment : Fin (n + m) → Fin d,
        edgeWeight M (disjointEdges left right) assignment) =
      ∑ pair : (Fin n → Fin d) × (Fin m → Fin d),
        edgeWeight M left pair.1 * edgeWeight M right pair.2 := by
          apply Fintype.sum_equiv e
          intro assignment
          rw [edgeWeight_disjointEdges]
          have hleft :
              (fun i : Fin n => assignment (Fin.castAdd m i)) =
                (splitAssignment n m d assignment).1 := by
            funext i
            exact (splitAssignment_left assignment i).symm
          have hright :
              (fun i : Fin m => assignment (Fin.natAdd n i)) =
                (splitAssignment n m d assignment).2 := by
            funext i
            exact (splitAssignment_right assignment i).symm
          rw [hleft, hright]
    _ =
      (∑ assignment : Fin n → Fin d,
        edgeWeight M left assignment) *
        (∑ assignment : Fin m → Fin d,
          edgeWeight M right assignment) := by
            rw [Fintype.sum_prod_type]
            exact (Fintype.sum_mul_sum
              (fun assignment => edgeWeight M left assignment)
              (fun assignment => edgeWeight M right assignment)).symm

/-- An edgeless graph contributes one independent domain choice at each
declared vertex, including in the zero-vertex case. -/
theorem value_edgeless {R : Type u} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R) (n : ℕ) :
    value M (ofEdges n []) = (d : R) ^ n := by
  rw [value_ofEdges_eq_list]
  simp [edgeWeight]

/-- The combined public graph word has a polynomial size bound in the
two vertex and edge counts. -/
theorem bitEncoding_size_disjointEdges_le {n m : ℕ}
    (left : List (Fin n × Fin n))
    (right : List (Fin m × Fin m)) :
    bitEncoding.size
        (ofEdges (n + m) (disjointEdges left right)) ≤
      8 * (n + m + 2) * (left.length + right.length + 1) := by
  simpa [disjointEdges] using
    (bitEncoding_size_ofEdges_le (n + m)
      (disjointEdges left right))

/-- Edge order does not affect the fixed-matrix graph sum. -/
theorem value_ofEdges_perm {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    {left right : List (Fin n × Fin n)}
    (hperm : left.Perm right) :
    value M (ofEdges n left) = value M (ofEdges n right) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  apply Finset.sum_congr rfl
  intro assignment _
  unfold edgeWeight
  exact (hperm.map fun edge =>
    M (assignment edge.1) (assignment edge.2)).prod_eq

/-- For a symmetric matrix, choosing the orientation of each stored
undirected edge has no effect on the graph sum. -/
theorem value_ofEdges_reverse {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (hsymm : ∀ i j, M i j = M j i)
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n (edges.map Prod.swap)) =
      value M (ofEdges n edges) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  apply Finset.sum_congr rfl
  intro assignment _
  simp [edgeWeight, List.map_map, Function.comp_def, hsymm]

/-- Relabel all graph vertices by a finite permutation. -/
def relabelEdges {n : ℕ} (σ : Equiv.Perm (Fin n))
    (edges : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  edges.map fun edge => (σ edge.1, σ edge.2)

/-- Pull a vertex assignment back along a permutation. -/
def relabelAssignment {n d : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Fin d) ≃ (Fin n → Fin d) where
  toFun assignment := assignment ∘ σ
  invFun assignment := assignment ∘ σ.symm
  left_inv assignment := by
    funext i
    simp
  right_inv assignment := by
    funext i
    simp

/-- The matrix graph sum is invariant under renumbering vertices. -/
theorem value_ofEdges_relabel {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (σ : Equiv.Perm (Fin n))
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n (relabelEdges σ edges)) =
      value M (ofEdges n edges) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  apply Fintype.sum_equiv (relabelAssignment σ)
  intro assignment
  simp [edgeWeight, relabelEdges, relabelAssignment,
    List.map_map, Function.comp_def]

end Undec.Core.Holant.Problem.GraphMatrix
