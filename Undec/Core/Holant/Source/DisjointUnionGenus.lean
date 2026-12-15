module

public import Undec.Core.Holant.Source.DisjointUnionRotation
public import Undec.Core.Holant.Source.DisjointUnionRotationLeftZero
public import Undec.Core.Holant.Source.GeneratedComponentEulerIsomorphism
public import Undec.Core.Holant.Source.MapEulerSurgery
public import Undec.Core.Holant.Source.PairingParity

/-!
# Euler measure of a disjoint union with a joined boundary

When both input boundary blocks are nonempty, concatenating them joins two
old boundary rotation cycles. The join is one cross-component target swap;
the neutral Euler potential is unchanged. The edge counts add.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

/-- The first tagged boundary wrap flag. -/
def disjointUnionFirstWrap
    (first second : ShapeCode)
    (hfirstBoundary : 0 < first.boundaryCount) :
    Fin first.flagCount ⊕ Fin second.flagCount :=
  Sum.inl
    (first.boundaryFlag
      (Permutation.lastOfPositive hfirstBoundary))

/-- The second tagged boundary wrap flag. -/
def disjointUnionSecondWrap
    (first second : ShapeCode)
    (hsecondBoundary : 0 < second.boundaryCount) :
    Fin first.flagCount ⊕ Fin second.flagCount :=
  Sum.inr
    (second.boundaryFlag
      (Permutation.lastOfPositive hsecondBoundary))

/-- The cross-boundary rotation swap of disjoint union is an isomorphism
between the tagged sum system after one swap and the canonical output map. -/
noncomputable def disjointUnionSystemIsomorphism_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount) :
    PermutationSystem.Isomorphism
      ((PermutationSystem.sum
        (canonicalComponentSystem first hfirst)
        (canonicalComponentSystem second hsecond)).swapLeft
          (disjointUnionFirstWrap first second hfirstBoundary)
          (disjointUnionSecondWrap first second hsecondBoundary))
      (canonicalComponentSystem
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)) where
  pointEquiv := finSumFinEquiv
  left_commutes := by
    intro point
    change
      finSumFinEquiv
        ((disjointUnionBoundarySwap
            first second hfirstBoundary hsecondBoundary *
          Equiv.Perm.sumCongr
            (canonicalRotation first hfirst)
            (canonicalRotation second hsecond)) point) =
        canonicalRotation
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          (finSumFinEquiv point)
    exact disjointUnion_rotation_intertwines_of_nonempty
      first second hfirst hsecond
      hfirstBoundary hsecondBoundary point
  right_commutes := by
    intro point
    exact disjointUnion_pairing_intertwines
      first second hfirst hsecond point

/-- With an empty first boundary block, the union system is just the
transported sum of the two old systems. -/
noncomputable def disjointUnionSystemIsomorphism_of_left_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : first.boundaryCount = 0) :
    PermutationSystem.Isomorphism
      (PermutationSystem.sum
        (canonicalComponentSystem first hfirst)
        (canonicalComponentSystem second hsecond))
      (canonicalComponentSystem
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)) where
  pointEquiv := finSumFinEquiv
  left_commutes := by
    intro point
    exact disjointUnion_rotation_intertwines_of_left_zero
      first second hfirst hsecond hfirstBoundary point
  right_commutes := by
    intro point
    exact disjointUnion_pairing_intertwines
      first second hfirst hsecond point

/-- With an empty second boundary block, the union system is also the
transported sum of the two old systems. -/
noncomputable def disjointUnionSystemIsomorphism_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0) :
    PermutationSystem.Isomorphism
      (PermutationSystem.sum
        (canonicalComponentSystem first hfirst)
        (canonicalComponentSystem second hsecond))
      (canonicalComponentSystem
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)) where
  pointEquiv := finSumFinEquiv
  left_commutes := by
    intro point
    exact disjointUnion_rotation_intertwines_of_right_zero
      first second hfirst hsecond hsecondBoundary point
  right_commutes := by
    intro point
    exact disjointUnion_pairing_intertwines
      first second hfirst hsecond point

/-- Joining two nonempty boundary cycles leaves the rotation-sensitive
component-Euler potential equal to the sum of the old potentials. -/
theorem disjointUnion_eulerPotential_eq_add_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount) :
    (canonicalComponentSystem
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).eulerPotential =
      (canonicalComponentSystem first hfirst).eulerPotential +
        (canonicalComponentSystem second hsecond).eulerPotential := by
  let firstSystem := canonicalComponentSystem first hfirst
  let secondSystem := canonicalComponentSystem second hsecond
  let summed := PermutationSystem.sum firstSystem secondSystem
  let firstWrap :=
    disjointUnionFirstWrap first second hfirstBoundary
  let secondWrap :=
    disjointUnionSecondWrap first second hsecondBoundary
  have hseparate : ¬ summed.Connected firstWrap secondWrap := by
    intro hconnected
    exact (PermutationSystem.sum_connected_iff
      firstSystem secondSystem firstWrap secondWrap).mp hconnected
  calc
    (canonicalComponentSystem
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)).eulerPotential =
        (summed.swapLeft firstWrap secondWrap).eulerPotential :=
      (disjointUnionSystemIsomorphism_of_nonempty
        first second hfirst hsecond
        hfirstBoundary hsecondBoundary).eulerPotential_eq.symm
    _ = summed.eulerPotential :=
      summed.eulerPotential_swapLeft_eq_of_not_connected
        hseparate
    _ = firstSystem.eulerPotential +
          secondSystem.eulerPotential :=
      PermutationSystem.eulerPotential_sum
        firstSystem secondSystem

/-- The canonical disjoint union's Euler potential is additive for every
pair of boundary sizes, including either empty boundary block. -/
theorem disjointUnion_eulerPotential_eq_add
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    (canonicalComponentSystem
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).eulerPotential =
      (canonicalComponentSystem first hfirst).eulerPotential +
        (canonicalComponentSystem second hsecond).eulerPotential := by
  by_cases hfirstZero : first.boundaryCount = 0
  · exact
      (disjointUnionSystemIsomorphism_of_left_zero
        first second hfirst hsecond hfirstZero).eulerPotential_eq.symm.trans
        (PermutationSystem.eulerPotential_sum
          (canonicalComponentSystem first hfirst)
          (canonicalComponentSystem second hsecond))
  by_cases hsecondZero : second.boundaryCount = 0
  · exact
      (disjointUnionSystemIsomorphism_of_right_zero
        first second hfirst hsecond hsecondZero).eulerPotential_eq.symm.trans
        (PermutationSystem.eulerPotential_sum
          (canonicalComponentSystem first hfirst)
          (canonicalComponentSystem second hsecond))
  · exact disjointUnion_eulerPotential_eq_add_of_nonempty
      first second hfirst hsecond
      (Nat.pos_of_ne_zero hfirstZero)
      (Nat.pos_of_ne_zero hsecondZero)

/-- The two well-formed pairing carriers have even sizes, so the union's
edge count is the sum of the old edge counts. -/
theorem disjointUnion_edgeCount_eq_add
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    (canonicalMap
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).edgeCount =
      (canonicalMap first hfirst).edgeCount +
        (canonicalMap second hsecond).edgeCount := by
  rcases flagCount_even first hfirst with ⟨firstEdges, hfirstFlags⟩
  rcases flagCount_even second hsecond with ⟨secondEdges, hsecondFlags⟩
  change
    (first.flagCount + second.flagCount) / 2 =
      first.flagCount / 2 + second.flagCount / 2
  omega

/-- Juxtaposition is additive on the exact component-Euler measure for
every pair of boundary sizes. -/
theorem disjointUnion_componentEulerMeasure_eq_add
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    (canonicalMap
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).componentEulerMeasure =
      (canonicalMap first hfirst).componentEulerMeasure +
        (canonicalMap second hsecond).componentEulerMeasure := by
  have hpotential :=
    disjointUnion_eulerPotential_eq_add
      first second hfirst hsecond
  have hedge :=
    disjointUnion_edgeCount_eq_add
      first second hfirst hsecond
  have houtputMeasure :
      (canonicalMap
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)).componentEulerMeasure =
        (canonicalComponentSystem
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)).eulerPotential +
          (canonicalMap
            (first.disjointUnion second)
            (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
              hfirst hsecond)).edgeCount :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond))
      (canonicalMap_wellFormed
        (first.disjointUnion second)
        (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond))
  have hfirstMeasure :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap first hfirst)
      (canonicalMap_wellFormed first hfirst)
  have hsecondMeasure :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap second hsecond)
      (canonicalMap_wellFormed second hsecond)
  calc
    _ = (canonicalComponentSystem
          (first.disjointUnion second)
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)).eulerPotential +
          (canonicalMap
            (first.disjointUnion second)
            (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
              hfirst hsecond)).edgeCount :=
      houtputMeasure
    _ = ((canonicalComponentSystem first hfirst).eulerPotential +
          (canonicalComponentSystem second hsecond).eulerPotential) +
          ((canonicalMap first hfirst).edgeCount +
            (canonicalMap second hsecond).edgeCount : ℕ) := by
      exact congrArg₂ (fun potential edgeCount : ℤ =>
        potential + edgeCount) hpotential
        (congrArg (fun count : ℕ => (count : ℤ)) hedge)
    _ = ((canonicalComponentSystem first hfirst).eulerPotential +
          (canonicalMap first hfirst).edgeCount) +
          ((canonicalComponentSystem second hsecond).eulerPotential +
            (canonicalMap second hsecond).edgeCount) := by
      push_cast
      ring
    _ = _ := by
      exact congrArg₂ (fun x y : ℤ => x + y)
        hfirstMeasure.symm hsecondMeasure.symm

/-- Componentwise total genus adds under code disjoint union, including
empty boundary blocks and closed components. -/
theorem disjointUnion_hasTotalGenus
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (firstGenus secondGenus : ℕ)
    (hfirstGenus :
      (canonicalMap first hfirst).HasTotalGenus firstGenus)
    (hsecondGenus :
      (canonicalMap second hsecond).HasTotalGenus secondGenus) :
    (canonicalMap
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).HasTotalGenus
          (firstGenus + secondGenus) := by
  apply (MapCode.hasTotalGenus_iff_componentEulerMeasure
    (canonicalMap
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond))
    (firstGenus + secondGenus)).mpr
  constructor
  · exact canonicalMap_wellFormed
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)
  · have hfirstMeasure :=
      ((MapCode.hasTotalGenus_iff_componentEulerMeasure
        (canonicalMap first hfirst) firstGenus).mp hfirstGenus).2
    have hsecondMeasure :=
      ((MapCode.hasTotalGenus_iff_componentEulerMeasure
        (canonicalMap second hsecond) secondGenus).mp hsecondGenus).2
    rw [disjointUnion_componentEulerMeasure_eq_add
      first second hfirst hsecond,
      hfirstMeasure, hsecondMeasure]
    push_cast
    ring

/-- Componentwise outer-planarity is preserved by disjoint union for every
pair of boundary sizes. -/
theorem disjointUnion_isComponentwiseOuterPlane
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstPlane : (canonicalMap first hfirst).HasTotalGenus 0)
    (hsecondPlane : (canonicalMap second hsecond).HasTotalGenus 0) :
    (canonicalMap
      (first.disjointUnion second)
      (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_wellFormed
        hfirst hsecond)).HasTotalGenus 0 := by
  simpa using
    disjointUnion_hasTotalGenus
      first second hfirst hsecond
      0 0 hfirstPlane hsecondPlane

end Undec.Core.Holant.Source.ShapeCode
