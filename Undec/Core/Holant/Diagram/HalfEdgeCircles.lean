module

public import Undec.Core.Holant.Diagram.HalfEdge
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Free circle factor in half-edge evaluation

The circle count is independent of flags, vertices and boundary ports.
Removing the count from a semantic diagram leaves each assignment and
vertex weight unchanged, and extracts one domain-cardinality factor per
circle from the finite evaluation sum.
-/


@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

variable {R : Type} {d : ℕ} {Boundary : Type}
variable [Fintype Boundary] [DecidableEq Boundary]

/-- Keep the full diagram and set only its free-circle count to zero. -/
def withoutCircles (diagram : HalfEdge R d Boundary) :
    HalfEdge R d Boundary :=
  { diagram with circles := 0 }

/-- Every free circle contributes one factor equal to the domain size. -/
theorem evaluate_eq_circleFactor [CommSemiring R]
    (diagram : HalfEdge R d Boundary)
    (boundaryAssignment : Boundary → Fin d) :
    diagram.evaluate boundaryAssignment =
      (d : R) ^ diagram.circles *
        diagram.withoutCircles.evaluate boundaryAssignment := by
  classical
  unfold evaluate withoutCircles
  simp only [pow_zero, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  have hcompat :
      ({diagram with circles := 0} : HalfEdge R d Boundary).Compatible
          assignment boundaryAssignment ↔
        diagram.Compatible assignment boundaryAssignment := Iff.rfl
  have hweight :
      ({diagram with circles := 0} : HalfEdge R d Boundary).assignmentWeight
          assignment = diagram.assignmentWeight assignment := rfl
  by_cases h : diagram.Compatible assignment boundaryAssignment
  · have hnew := hcompat.mpr h
    simp [h, hnew, hweight]
  · have hnew : ¬({diagram with circles := 0} : HalfEdge R d Boundary).Compatible
        assignment boundaryAssignment := fun hold => h (hcompat.mp hold)
    simp [h, hnew]

end Undec.Core.Holant.Diagram.HalfEdge
