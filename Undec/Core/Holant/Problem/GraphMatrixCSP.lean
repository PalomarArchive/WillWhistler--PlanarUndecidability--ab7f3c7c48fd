module

public import Undec.Core.Holant.Problem.CSPEncoding
public import Mathlib.Tactic.Linarith

/-!
# A fixed matrix as an encoded graph-homomorphism problem

One binary constraint occurrence represents one graph edge. The same
`RawInstance` format used by the CSP reduction layer supplies the public
encoding, including a unary vertex count that pays for isolated vertices.
The code permits loops and repeated edges; simple graph inputs form a
subclass. Keeping their ordered occurrences is useful for exact reduction
and query-writer identities.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.GraphMatrix

open scoped BigOperators

universe u

/-- The one-relation binary arity family, independent of the matrix. -/
def binaryFamily : IndexedArityFamily where
  signatureCount := 1
  arity := fun _ => 2

/-- A public, checked binary-constraint graph code. Every occurrence stores
two in-range vertex indices; the code can include isolated vertices. -/
abbrev Code := CSP.RawInstance.CheckedInstance binaryFamily

/-- The existing dimension-witnessed CSP bit encoding of graph codes. -/
def bitEncoding : BitEncoding Code :=
  CSP.RawInstance.checkedComplexityBitEncoding binaryFamily

/-- Encode an ordered edge list as the binary CSP graph code. The finite
vertex type includes vertices that occur in no edge. -/
def ofEdges (vertexCount : ℕ)
    (edges : List (Fin vertexCount × Fin vertexCount)) : Code := by
  let raw : CSP.RawInstance :=
    { variableCount := vertexCount
      constraints := edges.map fun edge =>
        { label := 0, scope := [edge.1.val, edge.2.val] } }
  refine ⟨raw, ?_⟩
  constructor
  intro item hitem
  obtain ⟨⟨first, second⟩, _hedge, rfl⟩ := List.mem_map.mp hitem
  refine ⟨by simp [binaryFamily], by simp [binaryFamily], ?_⟩
  intro value hvalue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
  rcases hvalue with hfirst | hsecond
  · subst value
    exact first.isLt
  · subst value
    exact second.isLt

/-- A fixed matrix interpreted as one ordered binary weighted relation. -/
def matrixLanguage {R : Type u} {d : ℕ}
    (M : Fin d → Fin d → R) : WeightedLanguage R d where
  signatureCount := 1
  arity := fun _ => 2
  signature := fun _ assignment => M (assignment 0) (assignment 1)

@[simp] theorem matrixLanguage_family {R : Type u} {d : ℕ}
    (M : Fin d → Fin d → R) :
    (matrixLanguage M).toIndexedArityFamily = binaryFamily :=
  rfl

/-- The exact fixed-matrix partition function of a public graph code. -/
def value {R : Type u} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (code : Code) : R :=
  (code.val.denoteWeighted (matrixLanguage M) code.prop).partitionFunction

/-- The graph-matrix sum has one choice of a matrix index per declared
vertex and one matrix factor per stored edge occurrence. -/
theorem value_eq_sum {R : Type u} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (code : Code) :
    value M code =
      ∑ assignment : Fin code.val.variableCount → Fin d,
        ∏ edge : Fin code.val.constraints.length,
          M (assignment (code.val.variableAt code.prop edge
              ⟨0, by simp [binaryFamily]⟩))
            (assignment (code.val.variableAt code.prop edge
              ⟨1, by simp [binaryFamily]⟩)) := by
  rfl

/-- An ordered edge list evaluates to the usual matrix graph-homomorphism
sum, with repeated edges contributing repeated factors. -/
theorem value_ofEdges {R : Type u} [CommSemiring R] {d n : ℕ}
    (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n edges) =
      ∑ assignment : Fin n → Fin d,
        ∏ edge : Fin edges.length,
          M (assignment (edges[edge].1))
            (assignment (edges[edge].2)) := by
  classical
  simp [value, ofEdges, CSP.WeightedInstance.partitionFunction,
    CSP.WeightedInstance.assignmentWeight,
    CSP.WeightedInstance.localAssignment,
    CSP.RawInstance.denoteWeighted, CSP.RawInstance.variableAt,
    CSP.RawInstance.constraintAt, Encoding.Table.boundedEntry,
    Encoding.Table.entry, matrixLanguage]
  apply Finset.sum_congr rfl
  intro assignment _
  let edgeEquiv :
      Fin ((edges.map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          CSP.RawConstraint)).length) ≃ Fin edges.length :=
    finCongr (by simp)
  apply Fintype.prod_equiv edgeEquiv
  intro edge
  have hindex : (edgeEquiv edge).val = edge.val := by
    simp [edgeEquiv]
  simp only [hindex]

/-- The unary vertex-count field pays for every vertex, including isolated
ones, in the public graph-code input. -/
theorem vertexCount_le_bitEncoding_size (code : Code) :
    code.val.variableCount ≤ bitEncoding.size code := by
  exact CSP.RawInstance.variableCount_le_complexityBitEncoding_size code.val

/-- The complete public word also pays for every edge occurrence. -/
theorem edgeCount_le_bitEncoding_size (code : Code) :
    code.val.constraints.length ≤ bitEncoding.size code := by
  exact CSP.RawInstance.constraints_length_le_complexityBitEncoding_size code.val

/-- The dimension-witnessed public word for an edge list has polynomial
length, including all isolated vertices. This coarse bound uses only the
declared vertex count and number of edge occurrences. -/
theorem bitEncoding_size_ofEdges_le (n : ℕ)
    (edges : List (Fin n × Fin n)) :
    bitEncoding.size (ofEdges n edges) ≤
      8 * (n + 2) * (edges.length + 1) := by
  have hitem :
      ∀ item ∈ (edges.map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          CSP.RawConstraint)),
        CSP.RawConstraint.bitEncoding.size item ≤ 4 * n + 7 := by
    intro item hmem
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hmem
    have hfirst : Undec.Core.Holant.natBitEncoding.size edge.1.val ≤ n := by
      rw [Undec.Core.Holant.natBitEncoding_size_eq_natSize]
      exact (Undec.Core.Holant.natSize_le_self _).trans (Nat.le_of_lt edge.1.isLt)
    have hsecond : Undec.Core.Holant.natBitEncoding.size edge.2.val ≤ n := by
      rw [Undec.Core.Holant.natBitEncoding_size_eq_natSize]
      exact (Undec.Core.Holant.natSize_le_self _).trans (Nat.le_of_lt edge.2.isLt)
    have hzero : Undec.Core.Holant.natBitEncoding.size 0 = 0 := by decide
    simp only [CSP.RawConstraint.bitEncoding_size,
      Undec.Core.Holant.listBitEncoding_size,
      Undec.Core.Holant.listEncodingTokenCount, hzero]
    omega
  have hlist := Undec.Core.Holant.listBitEncoding_size_le
    CSP.RawConstraint.bitEncoding
    (edges.map fun edge =>
      ({ label := 0, scope := [edge.1.val, edge.2.val] } :
        CSP.RawConstraint))
    (4 * n + 7) hitem
  simp only [List.length_map] at hlist
  change CSP.RawInstance.complexityBitEncoding.size
      (ofEdges n edges).val ≤ _
  rw [CSP.RawInstance.complexityBitEncoding_size]
  change 2 * Undec.Core.Holant.unaryNatBitEncoding.size n + 1 +
      (Undec.Core.Holant.listBitEncoding CSP.RawConstraint.bitEncoding).size
        (edges.map fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            CSP.RawConstraint)) ≤ _
  rw [Undec.Core.Holant.unaryNatBitEncoding_size]
  nlinarith

end Undec.Core.Holant.Problem.GraphMatrix
