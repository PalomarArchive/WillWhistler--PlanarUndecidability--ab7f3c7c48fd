module

public import Undec.Core.Holant.Diagram.Code
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Nat.Cast.Basic

/-!
# Coefficient change for finite open diagrams

Mapping every vertex tensor through a semiring homomorphism commutes with
the finite assignment sum, vertex product, compatibility indicators and
free-circle factor. This is the open-diagram counterpart of coefficient
change for the closed bipartite Holant statement.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable {domainCardinality : ℕ}

/-- Mapping all vertex tensors commutes with evaluating an open numeric
diagram, including empty domains, nullary vertices and free circles. -/
theorem evaluate_mapCoefficients
    (f : R →+* S)
    (code : ShapeCode) (hwell : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (assignment : Fin code.boundaryCount → Domain domainCardinality) :
    (code.denote hwell
      (fun vertex values => f (signature vertex values))).evaluate
        assignment =
      f ((code.denote hwell signature).evaluate assignment) := by
  classical
  unfold HalfEdge.evaluate
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro flagAssignment _
  have hcompatible :
      (code.denote hwell
          (fun vertex values => f (signature vertex values))).Compatible
            flagAssignment assignment =
        (code.denote hwell signature).Compatible
          flagAssignment assignment := rfl
  by_cases hcompat :
      (code.denote hwell
        (fun vertex values => f (signature vertex values))).Compatible
        flagAssignment assignment
  · have horig :
        (code.denote hwell signature).Compatible
          flagAssignment assignment := by
      simpa only [hcompatible] using hcompat
    simp only [ite_eq_left hcompat, ite_eq_left horig, map_mul, map_pow]
    congr 1
    exact congrArg (· ^ code.circles)
      (map_natCast f domainCardinality).symm
    simp [HalfEdge.assignmentWeight, map_prod]
    rfl
  · have horig :
        ¬(code.denote hwell signature).Compatible
          flagAssignment assignment := by
      simpa only [hcompatible] using hcompat
    simp only [ite_eq_right hcompat, ite_eq_right horig, map_zero]

end Undec.Core.Holant.Diagram.ShapeCode
