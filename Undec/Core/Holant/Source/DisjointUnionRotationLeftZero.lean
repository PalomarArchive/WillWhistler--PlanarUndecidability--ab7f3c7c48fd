module

public import Undec.Core.Holant.Source.DisjointUnionRotation

/-!
# Disjoint union with an empty first boundary

An empty first boundary contributes no wrap-target swap. The canonical
rotation of the disjoint union is the transported sum of the old rotations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

/-- With an empty first boundary block, the summed boundary predecessor is
already the union's canonical boundary predecessor. -/
theorem disjointUnion_rotation_boundary_of_left_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : first.boundaryCount = 0)
    (position :
      Fin first.boundaryCount ⊕ Fin second.boundaryCount) :
    finSumFinEquiv
      (boundaryFlagSum first second
        ((Equiv.Perm.sumCongr
          (finRotate first.boundaryCount).symm
          (finRotate second.boundaryCount).symm) position)) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (finSumFinEquiv
          (boundaryFlagSum first second position)) := by
  calc
    finSumFinEquiv
        (boundaryFlagSum first second
          ((Equiv.Perm.sumCongr
            (finRotate first.boundaryCount).symm
            (finRotate second.boundaryCount).symm) position)) =
        (first.disjointUnion second).boundaryFlag
          (finSumFinEquiv
            ((Equiv.Perm.sumCongr
              (finRotate first.boundaryCount).symm
              (finRotate second.boundaryCount).symm) position)) :=
      disjointUnion_boundaryFlagSum first second _
    _ = (first.disjointUnion second).boundaryFlag
          ((finRotate
            (first.boundaryCount + second.boundaryCount)).symm
            (finSumFinEquiv position)) := by
      have hindex :
          finSumFinEquiv
            ((Equiv.Perm.sumCongr
              (finRotate first.boundaryCount).symm
              (finRotate second.boundaryCount).symm) position) =
            (finRotate
              (first.boundaryCount + second.boundaryCount)).symm
              (finSumFinEquiv position) := by
        cases position with
        | inl point =>
            exact Fin.elim0 (Fin.cast hfirstBoundary point)
        | inr point =>
            rw [hfirstBoundary]
            exact Permutation.finSumFinEquiv_sumPredecessor_left_zero
              second.boundaryCount (Sum.inr point)
      exact congrArg (first.disjointUnion second).boundaryFlag hindex
    _ = canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).boundaryFlag
            (finSumFinEquiv position)) := by
      rw [canonicalRotation_boundary]
    _ = canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          (finSumFinEquiv
            (boundaryFlagSum first second position)) := by
      rw [disjointUnion_boundaryFlagSum]

/-- If the first boundary is empty, the entire union rotation is the
transported sum of the old canonical rotations. -/
theorem disjointUnion_rotation_intertwines_of_left_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : first.boundaryCount = 0)
    (point : Fin first.flagCount ⊕ Fin second.flagCount) :
    finSumFinEquiv
      ((Equiv.Perm.sumCongr
        (canonicalRotation first hfirst)
        (canonicalRotation second hsecond)) point) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (finSumFinEquiv point) := by
  cases point with
  | inl point =>
      cases hattach : first.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hfirst.portFlag_complete vertex point hattach
          rw [← hport]
          exact disjointUnion_rotation_port_left
            first second hfirst hsecond vertex port
      | inr boundary =>
          exact Fin.elim0 (Fin.cast hfirstBoundary boundary)
  | inr point =>
      cases hattach : second.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hsecond.portFlag_complete vertex point hattach
          rw [← hport]
          exact disjointUnion_rotation_port_right
            first second hfirst hsecond vertex port
      | inr boundary =>
          have hflag :=
            hsecond.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [Equiv.Perm.sumCongr_apply]
          change
            finSumFinEquiv
              (Sum.inr
                (canonicalRotation second hsecond
                  (second.boundaryFlag boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                (finSumFinEquiv
                  (Sum.inr (second.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            finSumFinEquiv
              (boundaryFlagSum first second
                ((Equiv.Perm.sumCongr
                  (finRotate first.boundaryCount).symm
                  (finRotate second.boundaryCount).symm)
                  (Sum.inr boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                (finSumFinEquiv
                  (boundaryFlagSum first second
                    (Sum.inr boundary)))
          exact disjointUnion_rotation_boundary_of_left_zero
            first second hfirst hsecond
            hfirstBoundary (Sum.inr boundary)

end Undec.Core.Holant.Source.ShapeCode
