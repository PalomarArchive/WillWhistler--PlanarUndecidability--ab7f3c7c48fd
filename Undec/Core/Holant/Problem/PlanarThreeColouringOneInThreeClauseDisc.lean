module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenShape
public import Undec.Core.Holant.Source.MapOrderedShapePresentation
public import Undec.Core.Holant.Diagram.CodeSubstitutionEncoding

/-!
# Ordered three-port clause-disc insertion

An ordered vertex presentation makes the cyclic incidence order at a
degree-three clause site explicit. The checked three-port clause cell
can be substituted there with reversed boundary order. The resulting
closed map is structurally well formed and componentwise planar; its
size and shape-code bit bound are explicit.

The output is a componentwise planar `MapCode`. A connectedness theorem,
colouring restriction theorem, synchronized reference frame, and a
public-word TM2 writer are additional obligations before this can be
used as an official counting reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

set_option maxRecDepth 4096

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

include hplane hdegree

omit hplane in
private theorem clauseDisc_interface :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

/-- The exact dependent-code substitution at one ordered degree-three
clause site. -/
noncomputable def insertOneInThreeClauseDisc : ShapeCode :=
  presentation.toShapeCode.substituteReversedBoundary
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (by exact clauseDisc_interface presentation clause hdegree)

theorem insertOneInThreeClauseDisc_wellFormed :
    (insertOneInThreeClauseDisc presentation hplane clause hdegree).WellFormed :=
  ShapeCode.substituteReversedBoundary_wellFormed
    presentation.toShapeCode
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (clauseDisc_interface presentation clause hdegree)

/-- One clause disc adds 34 darts and 10 internal vertices. It leaves
the host's closed boundary empty. -/
theorem insertOneInThreeClauseDisc_sizes :
    (insertOneInThreeClauseDisc presentation hplane clause hdegree).flagCount =
      code.dartCount + 34 ∧
    (insertOneInThreeClauseDisc presentation hplane clause hdegree).vertexCount =
      presentation.vertexCount + 10 ∧
    (insertOneInThreeClauseDisc presentation hplane clause hdegree).boundaryCount =
      0 := by
  constructor
  · have hcount := ShapeCode.substituteReversedBoundary_flagCount
      presentation.toShapeCode
      (presentation.toShapeCode_wellFormed hplane.1)
      clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (clauseDisc_interface presentation clause hdegree)
    change
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree).flagCount =
        code.dartCount + 40 - 2 * presentation.arity clause at hcount
    rw [hcount, hdegree]
    omega
  constructor
  · have hcount := ShapeCode.substituteReversedBoundary_vertexCount
      presentation.toShapeCode
      (presentation.toShapeCode_wellFormed hplane.1)
      clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (clauseDisc_interface presentation clause hdegree)
    change
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree).vertexCount =
        presentation.vertexCount - 1 + 11 at hcount
    rw [hcount]
    have hpositive : 0 < presentation.vertexCount :=
      Nat.pos_of_ne_zero (by
        intro hzero
        exact Fin.elim0 (hzero ▸ clause))
    omega
  · have hcount := ShapeCode.substituteReversedBoundary_boundaryCount
      presentation.toShapeCode
      (presentation.toShapeCode_wellFormed hplane.1)
      clause oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      (clauseDisc_interface presentation clause hdegree)
    change
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree).boundaryCount = 0 at hcount
    exact hcount

omit hdegree in
private theorem presentation_canonical_isPlanar :
    (canonicalMap presentation.toShapeCode
      (presentation.toShapeCode_wellFormed hplane.1)).IsPlanar := by
  have hplanar : code.IsPlanar :=
    (code.isPlanar_iff_isPlane_of_connected
      hplane.2.2.1 hplane.2.1).2 hplane
  have hcanonical := toMapCode_eq_canonicalMap
    presentation.toEmbeddedShapeCode
    (presentation.toEmbeddedShapeCode_wellFormed hplane.1)
  change code = canonicalMap presentation.toShapeCode
    (presentation.toShapeCode_wellFormed hplane.1) at hcanonical
  rw [← hcanonical]
  exact hplanar

/-- Reversed-boundary substitution at any ordered degree-three site of
a certified plane map is componentwise planar. -/
theorem insertOneInThreeClauseDisc_isPlanar :
    (canonicalMap
      (insertOneInThreeClauseDisc presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_wellFormed
        presentation hplane clause hdegree)).IsPlanar := by
  exact ShapeCode.substituteReversedBoundary_isPlanar
    presentation.toShapeCode
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (clauseDisc_interface presentation clause hdegree)
    (presentation_canonical_isPlanar presentation hplane)
    oneInThreeClauseOpenShape_canonical_isPlanar

/-- The existing shape encoder gives a cubic bit-length bound in the
input ordered shape and the fixed cell. This is an output-size bound,
not yet a machine-time bound for the public planar-map word. -/
theorem insertOneInThreeClauseDisc_bitSize_le :
    ShapeCode.bitEncoding.size
      (insertOneInThreeClauseDisc presentation hplane clause hdegree) ≤
      27000 *
        (ShapeCode.bitEncoding.size presentation.toShapeCode +
          ShapeCode.bitEncoding.size oneInThreeClauseOpenShape + 1) ^ 3 :=
  ShapeCode.bitEncoding_size_substituteReversedBoundary_le
    presentation.toShapeCode
    (presentation.toShapeCode_wellFormed hplane.1)
    clause oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    (clauseDisc_interface presentation clause hdegree)

end Undec.Core.Holant.Problem
