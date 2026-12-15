module

public import Undec.Core.Holant.Diagram.CodeDisjoint
public import Undec.Core.Holant.Source.GeneratedComponentSum
public import Undec.Core.Holant.Source.PermutationCycleJoin
public import Undec.Core.Holant.Source.Substitution.Components

/-!
# Canonical rotation of shape-code disjoint union

Canonical `ShapeCode.disjointUnion` concatenates both ordered boundary
tables into one distinguished boundary cycle.  On the disjoint sum of the
old flag carriers:

* edge pairing is the plain sum;
* every internal vertex rotation is the plain sum; and
* when both boundary blocks are nonempty, the two predecessor cycles are
  joined by one cross-summand swap of their wrap targets.

This module proves only those exact permutation statements.  Count, Euler,
genus, and substitution consequences belong to later modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Boundary positions from two shapes, mapped to their flags while
retaining the summand tag. -/
def boundaryFlagSum
    (first second : ShapeCode) :
    Fin first.boundaryCount ⊕
        Fin second.boundaryCount →
      Fin first.flagCount ⊕
        Fin second.flagCount
  | Sum.inl boundary =>
      Sum.inl (first.boundaryFlag boundary)
  | Sum.inr boundary =>
      Sum.inr (second.boundaryFlag boundary)

/-- The tagged boundary-to-flag map is injective for two well-formed
shapes. -/
theorem boundaryFlagSum_injective
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    Function.Injective
      (boundaryFlagSum first second) := by
  intro source target hequal
  cases source with
  | inl source =>
      cases target with
      | inl target =>
          apply congrArg Sum.inl
          have hattach :=
            congrArg first.attach
              (Sum.inl.inj hequal)
          rw [
            hfirst.attach_boundaryFlag,
            hfirst.attach_boundaryFlag
          ] at hattach
          exact Sum.inr.inj hattach
      | inr target =>
          exact (Sum.inl_ne_inr hequal).elim
  | inr source =>
      cases target with
      | inl target =>
          exact (Sum.inr_ne_inl hequal).elim
      | inr target =>
          apply congrArg Sum.inr
          have hattach :=
            congrArg second.attach
              (Sum.inr.inj hequal)
          rw [
            hsecond.attach_boundaryFlag,
            hsecond.attach_boundaryFlag
          ] at hattach
          exact Sum.inr.inj hattach

/-- Segment compression sends a tagged old boundary flag to the
corresponding concatenated boundary flag. -/
theorem disjointUnion_boundaryFlagSum
    (first second : ShapeCode)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (boundaryFlagSum
          first second position) =
      (first.disjointUnion second).boundaryFlag
        ((@finSumFinEquiv
          first.boundaryCount
          second.boundaryCount)
          position) := by
  cases position with
  | inl boundary =>
      exact
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_boundaryFlag_castAdd
          first second boundary).symm
  | inr boundary =>
      exact
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_boundaryFlag_natAdd
          first second boundary).symm

/-- The edge pairing of dependent-code disjoint union is the transported
plain sum of the old pairings. -/
theorem disjointUnion_pairing_intertwines
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (point :
      Fin first.flagCount ⊕
        Fin second.flagCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((Equiv.Perm.sumCongr
          (canonicalComponentSystem
            first hfirst).right
          (canonicalComponentSystem
            second hsecond).right)
          point) =
      (first.disjointUnion second).pairing
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point) := by
  change
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((Equiv.Perm.sumCongr
          (HalfEdge.pairingPermutation
            (first.structuralDiagram hfirst))
          (HalfEdge.pairingPermutation
            (second.structuralDiagram hsecond)))
          point) =
      (first.disjointUnion second).pairing
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point)
  cases point with
  | inl point =>
      exact
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_pairing_castAdd
          first second point).symm
  | inr point =>
      exact
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_pairing_natAdd
          first second point).symm

/-- Tagged wrap flags whose target swap joins two nonempty boundary
predecessor cycles. -/
def disjointUnionBoundarySwap
    (first second : ShapeCode)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount) :
    Equiv.Perm
      (Fin first.flagCount ⊕
        Fin second.flagCount) :=
  Equiv.swap
    (Sum.inl
      (first.boundaryFlag
        (Permutation.lastOfPositive
          hfirstBoundary)))
    (Sum.inr
      (second.boundaryFlag
        (Permutation.lastOfPositive
          hsecondBoundary)))

/-- The canonical rotation at an initial-segment internal port is the
transported old canonical rotation. -/
theorem disjointUnion_rotation_port_left
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (vertex : Fin first.vertexCount)
    (port : Fin (first.arity vertex)) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (Sum.inl
          (canonicalRotation first hfirst
            (first.portFlag vertex port))) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          (Sum.inl
            (first.portFlag vertex port))) := by
  rw [canonicalRotation_port]
  change
    Fin.castAdd second.flagCount
        (first.portFlag vertex
          ((finRotate
            (first.arity vertex)).symm port)) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (Fin.castAdd second.flagCount
          (first.portFlag vertex port))
  have hinput :=
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_castAdd
      first second vertex
      (Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
        first second vertex port)
  have houtput :=
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_castAdd
      first second vertex
      (Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
        first second vertex
        ((finRotate
          (first.arity vertex)).symm port))
  have hinputClean :
      (first.disjointUnion second).portFlag
          (Fin.castAdd second.vertexCount vertex)
          (Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
            first second vertex port) =
        Fin.castAdd second.flagCount
          (first.portFlag vertex port) := by
    simp [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion,
      Undec.Core.Holant.Diagram.ShapeCode.leftPortIn,
      Undec.Core.Holant.Diagram.ShapeCode.leftPort,
      Undec.Core.Holant.Diagram.ShapeCode.unionArity
    ]
  have houtputClean :
      (first.disjointUnion second).portFlag
          (Fin.castAdd second.vertexCount vertex)
          (Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
            first second vertex
              ((finRotate
                (first.arity vertex)).symm port)) =
        Fin.castAdd second.flagCount
          (first.portFlag vertex
            ((finRotate
              (first.arity vertex)).symm port)) := by
    simp [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion,
      Undec.Core.Holant.Diagram.ShapeCode.leftPortIn,
      Undec.Core.Holant.Diagram.ShapeCode.leftPort,
      Undec.Core.Holant.Diagram.ShapeCode.unionArity
    ]
  have hpredecessor :
      (finRotate
        ((first.disjointUnion second).arity
          (Fin.castAdd
            second.vertexCount vertex))).symm
          (Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
            first second vertex port) =
        Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
          first second vertex
            ((finRotate
              (first.arity vertex)).symm port) := by
    simpa only [
      Undec.Core.Holant.Diagram.ShapeCode.leftPortIn
    ] using
      Permutation.finRotate_symm_cast
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_castAdd
          first second vertex).symm
        port
  rw [← hinputClean, canonicalRotation_port,
    hpredecessor, houtputClean]

/-- The canonical rotation at a following-segment internal port is the
transported old canonical rotation. -/
theorem disjointUnion_rotation_port_right
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (vertex : Fin second.vertexCount)
    (port : Fin (second.arity vertex)) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (Sum.inr
          (canonicalRotation second hsecond
            (second.portFlag vertex port))) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          (Sum.inr
            (second.portFlag vertex port))) := by
  rw [canonicalRotation_port]
  change
    Fin.natAdd first.flagCount
        (second.portFlag vertex
          ((finRotate
            (second.arity vertex)).symm port)) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (Fin.natAdd first.flagCount
          (second.portFlag vertex port))
  have hinput :=
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_natAdd
      first second vertex
      (Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
        first second vertex port)
  have houtput :=
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_natAdd
      first second vertex
      (Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
        first second vertex
        ((finRotate
          (second.arity vertex)).symm port))
  have hinputClean :
      (first.disjointUnion second).portFlag
          (Fin.natAdd first.vertexCount vertex)
          (Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
            first second vertex port) =
        Fin.natAdd first.flagCount
          (second.portFlag vertex port) := by
    simp [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion,
      Undec.Core.Holant.Diagram.ShapeCode.rightPortIn,
      Undec.Core.Holant.Diagram.ShapeCode.rightPort,
      Undec.Core.Holant.Diagram.ShapeCode.unionArity
    ]
  have houtputClean :
      (first.disjointUnion second).portFlag
          (Fin.natAdd first.vertexCount vertex)
          (Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
            first second vertex
              ((finRotate
                (second.arity vertex)).symm port)) =
        Fin.natAdd first.flagCount
          (second.portFlag vertex
            ((finRotate
              (second.arity vertex)).symm port)) := by
    simp [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion,
      Undec.Core.Holant.Diagram.ShapeCode.rightPortIn,
      Undec.Core.Holant.Diagram.ShapeCode.rightPort,
      Undec.Core.Holant.Diagram.ShapeCode.unionArity
    ]
  have hpredecessor :
      (finRotate
        ((first.disjointUnion second).arity
          (Fin.natAdd
            first.vertexCount vertex))).symm
          (Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
            first second vertex port) =
        Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
          first second vertex
            ((finRotate
              (second.arity vertex)).symm port) := by
    simpa only [
      Undec.Core.Holant.Diagram.ShapeCode.rightPortIn
    ] using
      Permutation.finRotate_symm_cast
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_natAdd
          first second vertex).symm
        port
  rw [← hinputClean, canonicalRotation_port,
    hpredecessor, houtputClean]

/-- On the concatenated boundary, the wrap-target swap of the two old
boundary predecessor cycles is exactly the new canonical boundary
predecessor. -/
theorem disjointUnion_rotation_boundary_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second
            ((Equiv.Perm.sumCongr
              (finRotate
                first.boundaryCount).symm
              (finRotate
                second.boundaryCount).symm)
              position))) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          (boundaryFlagSum
            first second position)) := by
  let firstLast :=
    Permutation.lastOfPositive
      hfirstBoundary
  let secondLast :=
    Permutation.lastOfPositive
      hsecondBoundary
  let oldPredecessor :=
    Equiv.Perm.sumCongr
      (finRotate first.boundaryCount).symm
      (finRotate second.boundaryCount).symm
  have hswap
      (point :
        Fin first.boundaryCount ⊕
          Fin second.boundaryCount) :
      disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second point) =
        boundaryFlagSum first second
          (Equiv.swap
            (Sum.inl firstLast)
            (Sum.inr secondLast)
            point) := by
    exact
      (boundaryFlagSum_injective
        first second hfirst hsecond).swap_apply
          (Sum.inl firstLast)
          (Sum.inr secondLast)
          point
  calc
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second
            (oldPredecessor position))) =
        (@finSumFinEquiv
          first.flagCount second.flagCount)
          (boundaryFlagSum first second
            (Equiv.swap
              (Sum.inl firstLast)
              (Sum.inr secondLast)
              (oldPredecessor position))) := by
      rw [hswap]
    _ =
        (first.disjointUnion second).boundaryFlag
          ((@finSumFinEquiv
            first.boundaryCount
            second.boundaryCount)
            (Equiv.swap
              (Sum.inl firstLast)
              (Sum.inr secondLast)
              (oldPredecessor position))) := by
      exact disjointUnion_boundaryFlagSum
        first second _
    _ =
        (first.disjointUnion second).boundaryFlag
          ((finRotate
            (first.boundaryCount +
              second.boundaryCount)).symm
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      congr 1
      simpa only [
        firstLast,
        secondLast,
        oldPredecessor,
        Equiv.Perm.mul_apply
      ] using
        Permutation.finSumFinEquiv_swap_sumPredecessor
          first.boundaryCount
          second.boundaryCount
          hfirstBoundary hsecondBoundary
          position
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).boundaryFlag
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      rw [canonicalRotation_boundary]
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flagCount second.flagCount)
            (boundaryFlagSum
              first second position)) := by
      rw [disjointUnion_boundaryFlagSum]

/-- When both boundary blocks are nonempty, the full canonical rotation of
dependent-code disjoint union is the transported sum rotation followed by
one cross-boundary wrap-target swap. -/
theorem disjointUnion_rotation_intertwines_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount)
    (point :
      Fin first.flagCount ⊕
        Fin second.flagCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((disjointUnionBoundarySwap
            first second
            hfirstBoundary hsecondBoundary *
          Equiv.Perm.sumCongr
            (canonicalRotation first hfirst)
            (canonicalRotation second hsecond))
          point) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point) := by
  cases point with
  | inl point =>
      cases hattach : first.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hfirst.portFlag_complete
              vertex point hattach
          rw [← hport]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inl
                    (canonicalRotation first hfirst
                      (first.portFlag vertex port)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (Sum.inl
                    (first.portFlag vertex port)))
          unfold disjointUnionBoundarySwap
          rw [
            Equiv.swap_apply_of_ne_of_ne
              (by
                intro hequal
                have hflag :=
                  Sum.inl.inj hequal
                have hattachment :=
                  congrArg first.attach hflag
                rw [
                  canonicalRotation_port,
                  hfirst.attach_portFlag,
                  hfirst.attach_boundaryFlag
                ] at hattachment
                exact Sum.inl_ne_inr hattachment)
              (by simp)
          ]
          exact
            disjointUnion_rotation_port_left
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hfirst.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [
            Equiv.Perm.mul_apply,
            Equiv.Perm.sumCongr_apply
          ]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inl
                    (canonicalRotation first hfirst
                      (first.boundaryFlag boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (Sum.inl
                    (first.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (boundaryFlagSum first second
                    ((Equiv.Perm.sumCongr
                      (finRotate
                        first.boundaryCount).symm
                      (finRotate
                        second.boundaryCount).symm)
                      (Sum.inl boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (boundaryFlagSum
                    first second
                    (Sum.inl boundary)))
          exact
            disjointUnion_rotation_boundary_of_nonempty
              first second hfirst hsecond
              hfirstBoundary hsecondBoundary
              (Sum.inl boundary)
  | inr point =>
      cases hattach : second.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hsecond.portFlag_complete
              vertex point hattach
          rw [← hport]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inr
                    (canonicalRotation second hsecond
                      (second.portFlag vertex port)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (Sum.inr
                    (second.portFlag vertex port)))
          unfold disjointUnionBoundarySwap
          rw [
            Equiv.swap_apply_of_ne_of_ne
              (by simp)
              (by
                intro hequal
                have hflag :=
                  Sum.inr.inj hequal
                have hattachment :=
                  congrArg second.attach hflag
                rw [
                  canonicalRotation_port,
                  hsecond.attach_portFlag,
                  hsecond.attach_boundaryFlag
                ] at hattachment
                exact Sum.inl_ne_inr hattachment)
          ]
          exact
            disjointUnion_rotation_port_right
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hsecond.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [
            Equiv.Perm.mul_apply,
            Equiv.Perm.sumCongr_apply
          ]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inr
                    (canonicalRotation second hsecond
                      (second.boundaryFlag boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (Sum.inr
                    (second.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (boundaryFlagSum first second
                    ((Equiv.Perm.sumCongr
                      (finRotate
                        first.boundaryCount).symm
                      (finRotate
                        second.boundaryCount).symm)
                      (Sum.inr boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (boundaryFlagSum
                    first second
                    (Sum.inr boundary)))
          exact
            disjointUnion_rotation_boundary_of_nonempty
              first second hfirst hsecond
              hfirstBoundary hsecondBoundary
              (Sum.inr boundary)

/-- If the following boundary block is empty, concatenation does not join
two boundary cycles: the summed old boundary predecessor is already the
new boundary predecessor. -/
theorem disjointUnion_rotation_boundary_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (boundaryFlagSum first second
          ((Equiv.Perm.sumCongr
            (finRotate
              first.boundaryCount).symm
            (finRotate
              second.boundaryCount).symm)
            position)) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          (boundaryFlagSum
            first second position)) := by
  calc
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (boundaryFlagSum first second
          ((Equiv.Perm.sumCongr
            (finRotate
              first.boundaryCount).symm
            (finRotate
              second.boundaryCount).symm)
            position)) =
        (first.disjointUnion second).boundaryFlag
          ((@finSumFinEquiv
            first.boundaryCount
            second.boundaryCount)
            ((Equiv.Perm.sumCongr
              (finRotate
                first.boundaryCount).symm
              (finRotate
                second.boundaryCount).symm)
              position)) := by
      exact disjointUnion_boundaryFlagSum
        first second _
    _ =
        (first.disjointUnion second).boundaryFlag
          ((finRotate
            (first.boundaryCount +
              second.boundaryCount)).symm
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      congr 1
      cases position with
      | inl position =>
          apply Fin.ext
          change
            ((finRotate
              first.boundaryCount).symm position).val =
              ((finRotate
                (first.boundaryCount +
                  second.boundaryCount)).symm
                (Fin.castAdd
                  second.boundaryCount position)).val
          have hfirstPositive :
              0 < first.boundaryCount :=
            Nat.zero_lt_of_lt position.isLt
          let firstZero : Fin first.boundaryCount :=
            ⟨0, hfirstPositive⟩
          by_cases hzero : position = firstZero
          · subst position
            letI : NeZero first.boundaryCount :=
              ⟨Nat.ne_of_gt
                hfirstPositive⟩
            letI :
                NeZero
                  (first.boundaryCount +
                    second.boundaryCount) :=
              ⟨by
                omega⟩
            have hfirstZero :
                firstZero =
                  (0 : Fin first.boundaryCount) :=
              Fin.ext rfl
            have hsumZero :
                Fin.castAdd
                    second.boundaryCount
                    (0 : Fin first.boundaryCount) =
                  (0 :
                    Fin
                      (first.boundaryCount +
                        second.boundaryCount)) :=
              Fin.ext rfl
            rw [
              hfirstZero,
              hsumZero,
              finRotate_symm_apply,
              finRotate_symm_apply,
              zero_sub,
              zero_sub
            ]
            rw [
              Permutation.finNegOne_val,
              Permutation.finNegOne_val
            ]
            omega
          · letI : NeZero first.boundaryCount :=
              ⟨Nat.ne_of_gt
                hfirstPositive⟩
            letI :
                NeZero
                  (first.boundaryCount +
                    second.boundaryCount) :=
              ⟨by
                have := position.isLt
                omega⟩
            have hzero' :
                position ≠
                  (0 : Fin first.boundaryCount) := by
              simpa [firstZero] using hzero
            have hsumNonzero :
                Fin.castAdd
                    second.boundaryCount position ≠
                  (0 :
                    Fin
                      (first.boundaryCount +
                        second.boundaryCount)) := by
              intro hequal
              apply hzero'
              apply Fin.ext
              have hvalue :=
                congrArg Fin.val hequal
              simpa using hvalue
            rw [
              coe_finRotate_symm_of_ne_zero
                hzero',
              coe_finRotate_symm_of_ne_zero
                hsumNonzero
            ]
            simp only [Fin.val_castAdd]
      | inr position =>
          exact
            Fin.elim0
              (Fin.cast hsecondBoundary position)
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).boundaryFlag
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      rw [canonicalRotation_boundary]
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flagCount second.flagCount)
            (boundaryFlagSum
              first second position)) := by
      rw [disjointUnion_boundaryFlagSum]

/-- If the following shape has empty boundary, the complete canonical
rotation of dependent-code disjoint union is the transported plain sum of
the old canonical rotations. -/
theorem disjointUnion_rotation_intertwines_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0)
    (point :
      Fin first.flagCount ⊕
        Fin second.flagCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((Equiv.Perm.sumCongr
          (canonicalRotation first hfirst)
          (canonicalRotation second hsecond))
          point) =
      canonicalRotation
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point) := by
  cases point with
  | inl point =>
      cases hattach : first.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hfirst.portFlag_complete
              vertex point hattach
          rw [← hport]
          exact
            disjointUnion_rotation_port_left
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hfirst.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [Equiv.Perm.sumCongr_apply]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (Sum.inl
                  (canonicalRotation first hfirst
                    (first.boundaryFlag boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (Sum.inl
                    (first.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flagCount second.flagCount)
                (boundaryFlagSum first second
                  ((Equiv.Perm.sumCongr
                    (finRotate
                      first.boundaryCount).symm
                    (finRotate
                      second.boundaryCount).symm)
                    (Sum.inl boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flagCount second.flagCount)
                  (boundaryFlagSum
                    first second
                    (Sum.inl boundary)))
          exact
            disjointUnion_rotation_boundary_of_right_zero
              first second hfirst hsecond
              hsecondBoundary (Sum.inl boundary)
  | inr point =>
      cases hattach : second.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hsecond.portFlag_complete
              vertex point hattach
          rw [← hport]
          exact
            disjointUnion_rotation_port_right
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          exact
            Fin.elim0
              (Fin.cast hsecondBoundary boundary)

/-- With an empty following boundary block, the union face permutation is
the transported plain sum of the two old face permutations. -/
theorem disjointUnion_face_intertwines_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0)
    (point :
      Fin first.flagCount ⊕
        Fin second.flagCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((Equiv.Perm.sumCongr
          (canonicalRotation first hfirst *
            HalfEdge.pairingPermutation
              (first.structuralDiagram hfirst))
          (canonicalRotation second hsecond *
            HalfEdge.pairingPermutation
              (second.structuralDiagram hsecond)))
          point) =
      (canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond) *
        HalfEdge.pairingPermutation
          ((first.disjointUnion second).structuralDiagram
            (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
              hfirst hsecond)))
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point) := by
  let firstPairing :=
    HalfEdge.pairingPermutation
      (first.structuralDiagram hfirst)
  let secondPairing :=
    HalfEdge.pairingPermutation
      (second.structuralDiagram hsecond)
  let summedPairing :=
    Equiv.Perm.sumCongr
      firstPairing secondPairing
  have hsumFace :
      (Equiv.Perm.sumCongr
        (canonicalRotation first hfirst *
          firstPairing)
        (canonicalRotation second hsecond *
          secondPairing))
          point =
        (Equiv.Perm.sumCongr
          (canonicalRotation first hfirst)
          (canonicalRotation second hsecond))
          (summedPairing point) := by
    cases point <;> rfl
  rw [hsumFace, Equiv.Perm.mul_apply]
  calc
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((Equiv.Perm.sumCongr
          (canonicalRotation first hfirst)
          (canonicalRotation second hsecond))
          (summedPairing point)) =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flagCount second.flagCount)
            (summedPairing point)) :=
      disjointUnion_rotation_intertwines_of_right_zero
        first second hfirst hsecond
        hsecondBoundary (summedPairing point)
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).pairing
            ((@finSumFinEquiv
              first.flagCount second.flagCount)
              point)) := by
      congr 1
      simpa only [
        summedPairing,
        firstPairing,
        secondPairing,
        canonicalComponentSystem_right
      ] using
        disjointUnion_pairing_intertwines
          first second hfirst hsecond point

/-- The same transport identifies the union face permutation with one
cross-boundary swap after the disjoint sum of the two old face
permutations. -/
theorem disjointUnion_face_intertwines_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount)
    (point :
      Fin first.flagCount ⊕
        Fin second.flagCount) :
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        ((disjointUnionBoundarySwap
            first second
            hfirstBoundary hsecondBoundary *
          Equiv.Perm.sumCongr
            (canonicalRotation first hfirst *
              HalfEdge.pairingPermutation
                (first.structuralDiagram hfirst))
            (canonicalRotation second hsecond *
              HalfEdge.pairingPermutation
                (second.structuralDiagram hsecond)))
          point) =
      (canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond) *
        HalfEdge.pairingPermutation
          ((first.disjointUnion second).structuralDiagram
            (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
              hfirst hsecond)))
        ((@finSumFinEquiv
          first.flagCount second.flagCount)
          point) := by
  let firstPairing :=
    HalfEdge.pairingPermutation
      (first.structuralDiagram hfirst)
  let secondPairing :=
    HalfEdge.pairingPermutation
      (second.structuralDiagram hsecond)
  let summedPairing :=
    Equiv.Perm.sumCongr
      firstPairing secondPairing
  have hsumFace :
      (Equiv.Perm.sumCongr
        (canonicalRotation first hfirst *
          firstPairing)
        (canonicalRotation second hsecond *
          secondPairing))
          point =
        (Equiv.Perm.sumCongr
          (canonicalRotation first hfirst)
          (canonicalRotation second hsecond))
          (summedPairing point) := by
    cases point <;> rfl
  rw [Equiv.Perm.mul_apply, hsumFace,
    Equiv.Perm.mul_apply]
  calc
    (@finSumFinEquiv
      first.flagCount second.flagCount)
        (disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          ((Equiv.Perm.sumCongr
            (canonicalRotation first hfirst)
            (canonicalRotation second hsecond))
            (summedPairing point))) =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flagCount second.flagCount)
            (summedPairing point)) :=
      disjointUnion_rotation_intertwines_of_nonempty
        first second hfirst hsecond
        hfirstBoundary hsecondBoundary
        (summedPairing point)
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).pairing
            ((@finSumFinEquiv
              first.flagCount second.flagCount)
              point)) := by
      congr 1
      simpa only [
        summedPairing,
        firstPairing,
        secondPairing,
        canonicalComponentSystem_right
      ] using
        disjointUnion_pairing_intertwines
          first second hfirst hsecond point

end ShapeCode

end Undec.Core.Holant.Source
