module

public import Undec.Core.Holant.Problem.GraphMatrixComponents

/-!
# Normal form for public fixed-matrix graph codes

The binary one-relation CSP validator guarantees that every stored
constraint is exactly a pair of in-range vertex indices. Extracting
those pairs and rebuilding the code recovers the original public input.
This makes edge-list graph algebra applicable to every validated input,
not just codes constructed with `ofEdges`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.GraphMatrix

/-- The ordered edge occurrences of a validated public graph code. -/
def edgesOfCode (code : Code) :
    List (Fin code.val.variableCount × Fin code.val.variableCount) :=
  List.ofFn fun index : Fin code.val.constraints.length =>
    (code.val.variableAt code.prop index ⟨0, by simp [binaryFamily]⟩,
     code.val.variableAt code.prop index ⟨1, by simp [binaryFamily]⟩)

@[simp] theorem edgesOfCode_length (code : Code) :
    (edgesOfCode code).length = code.val.constraints.length := by
  simp [edgesOfCode]

/-- Extracting edge pairs and rebuilding them gives the same validated
public graph code, including its declared isolated vertices. -/
theorem ofEdges_edgesOfCode (code : Code) :
    ofEdges code.val.variableCount (edgesOfCode code) = code := by
  apply Subtype.ext
  apply CSP.RawInstance.ext
  · rfl
  · change (edgesOfCode code).map (fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          CSP.RawConstraint)) = code.val.constraints
    rw [code.val.constraints_eq_ofFn_constraintAt]
    simp only [edgesOfCode, List.map_ofFn]
    congr 1
    funext index
    apply CSP.RawConstraint.ext
    · change 0 = (code.val.constraintAt index).label
      have hlabel :=
        (code.val.constraintAtWellFormed code.prop index).label_lt
      simp [binaryFamily] at hlabel
      omega
    · change [
        (code.val.variableAt code.prop index ⟨0, by simp [binaryFamily]⟩).val,
        (code.val.variableAt code.prop index ⟨1, by simp [binaryFamily]⟩).val] =
          (code.val.constraintAt index).scope
      rw [code.val.constraintAt_scope_eq_ofFn_variableAt code.prop index]
      simp [binaryFamily, List.ofFn_succ]

/-- Disjoint union as a total operation on validated public graph codes. -/
def disjointCode (left right : Code) : Code :=
  ofEdges (left.val.variableCount + right.val.variableCount)
    (disjointEdges (edgesOfCode left) (edgesOfCode right))

/-- Matrix graph values multiply on the public checked-code union. -/
theorem value_disjointCode {R : Type*} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (left right : Code) :
    value M (disjointCode left right) =
      value M left * value M right := by
  unfold disjointCode
  rw [value_disjointEdges, ofEdges_edgesOfCode,
    ofEdges_edgesOfCode]

/-- The complete public code for a disjoint union has a polynomial
bound in its declared vertex and edge counts. -/
theorem bitEncoding_size_disjointCode_le
    (left right : Code) :
    bitEncoding.size (disjointCode left right) ≤
      8 * (left.val.variableCount + right.val.variableCount + 2) *
        (left.val.constraints.length + right.val.constraints.length + 1) := by
  simpa [disjointCode] using
    (bitEncoding_size_disjointEdges_le
      (edgesOfCode left) (edgesOfCode right))

/-- The disjoint-union word is quadratically bounded by the sum of its
two complete public input lengths. -/
theorem bitEncoding_size_disjointCode_le_source
    (left right : Code) :
    bitEncoding.size (disjointCode left right) ≤
      8 * (bitEncoding.size left + bitEncoding.size right + 2) ^ 2 := by
  have hvertexLeft := vertexCount_le_bitEncoding_size left
  have hvertexRight := vertexCount_le_bitEncoding_size right
  have hedgeLeft := edgeCount_le_bitEncoding_size left
  have hedgeRight := edgeCount_le_bitEncoding_size right
  have hv :
      left.val.variableCount + right.val.variableCount + 2 ≤
        bitEncoding.size left + bitEncoding.size right + 2 := by
    omega
  have he :
      left.val.constraints.length + right.val.constraints.length + 1 ≤
        bitEncoding.size left + bitEncoding.size right + 2 := by
    omega
  have hproduct := Nat.mul_le_mul hv he
  have hcode := bitEncoding_size_disjointCode_le left right
  calc
    bitEncoding.size (disjointCode left right) ≤
        8 * (left.val.variableCount + right.val.variableCount + 2) *
          (left.val.constraints.length + right.val.constraints.length + 1) :=
      hcode
    _ ≤ 8 * (bitEncoding.size left + bitEncoding.size right + 2) ^ 2 := by
      simpa [pow_two, mul_assoc] using Nat.mul_le_mul_left 8 hproduct

end Undec.Core.Holant.Problem.GraphMatrix
