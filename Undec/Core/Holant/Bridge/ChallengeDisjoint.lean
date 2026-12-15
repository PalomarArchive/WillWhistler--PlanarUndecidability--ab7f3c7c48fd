module

public import Undec.Core.Holant.Statement.DisjointUnion
public import Undec.Core.Holant.Bridge.ChallengeSystem
public import Undec.Core.Holant.Source.GeneratedComponentSum

/-!
# Disjoint union and the statement's planar rotation system

The concrete edge renaming in `Statement.DisjointUnion` induces a canonical
sum equivalence on darts. The proofs below connect it to the finite
permutation and component calculus.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

/-- Darts of the two inputs are exactly the darts of their disjoint union. -/
def unionDartEquiv (first second : RawCode) :
    Dart first ⊕ Dart second ≃ Dart (first.disjointUnion second) where
  toFun
    | Sum.inl dart => (Fin.castAdd second.edgeCount dart.1, dart.2)
    | Sum.inr dart => (Fin.natAdd first.edgeCount dart.1, dart.2)
  invFun dart :=
    match (finSumFinEquiv.symm dart.1) with
    | Sum.inl edge => Sum.inl (edge, dart.2)
    | Sum.inr edge => Sum.inr (edge, dart.2)
  left_inv := by
    intro dart
    rcases dart with ⟨edge, side⟩ | ⟨edge, side⟩ <;>
      simp [finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
  right_inv := by
    intro dart
    rcases dart with ⟨edge, side⟩
    induction edge using Fin.addCases with
    | left edge => simp [finSumFinEquiv_symm_apply_castAdd]; rfl
    | right edge => simp [finSumFinEquiv_symm_apply_natAdd]; rfl

@[simp] theorem unionDartEquiv_inl (first second : RawCode)
    (dart : Dart first) :
    unionDartEquiv first second (Sum.inl dart) =
      (Fin.castAdd second.edgeCount dart.1, dart.2) := rfl

@[simp] theorem unionDartEquiv_inr (first second : RawCode)
    (dart : Dart second) :
    unionDartEquiv first second (Sum.inr dart) =
      (Fin.natAdd first.edgeCount dart.1, dart.2) := rfl

/-- Rotate independently in the two summands, then use the combined dart
numbering. -/
def unionRotation (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second)) :
    Equiv.Perm (Dart (first.disjointUnion second)) :=
  transportPerm (unionDartEquiv first second)
    (Equiv.Perm.sumCongr firstRotation secondRotation)

@[simp] theorem unionRotation_castAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (dart : Dart first) :
    unionRotation first second firstRotation secondRotation
      (Fin.castAdd second.edgeCount dart.1, dart.2) =
      (Fin.castAdd second.edgeCount (firstRotation dart).1,
        (firstRotation dart).2) := by
  change unionRotation first second firstRotation secondRotation
      (unionDartEquiv first second (Sum.inl dart)) =
    unionDartEquiv first second (Sum.inl (firstRotation dart))
  simp only [unionRotation, transportPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply]
  rfl

@[simp] theorem unionRotation_natAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (dart : Dart second) :
    unionRotation first second firstRotation secondRotation
      (Fin.natAdd first.edgeCount dart.1, dart.2) =
      (Fin.natAdd first.edgeCount (secondRotation dart).1,
        (secondRotation dart).2) := by
  change unionRotation first second firstRotation secondRotation
      (unionDartEquiv first second (Sum.inr dart)) =
    unionDartEquiv first second (Sum.inr (secondRotation dart))
  simp only [unionRotation, transportPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply]
  rfl

private theorem unionRotation_row_castAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (row : Row first.edgeCount) (side : Bool)
    (hrow : ∀ j : Fin row.ports.length,
      firstRotation (row.ports.get j, side) = (row.nextPort j, side))
    (i : Fin (row.mapEdges (Fin.castAdd second.edgeCount)).ports.length) :
    unionRotation first second firstRotation secondRotation
      ((row.mapEdges (Fin.castAdd second.edgeCount)).ports.get i, side) =
      ((row.mapEdges (Fin.castAdd second.edgeCount)).nextPort i, side) := by
  let j := Fin.cast
    (Row.mapEdges_ports_length (Fin.castAdd second.edgeCount) row) i
  rw [Row.get_mapEdges, Row.nextPort_mapEdges]
  have hsum := unionRotation_castAdd first second firstRotation secondRotation
    (row.ports.get j, side)
  have hcopy := congrArg
    (fun dart : Dart first =>
      (Fin.castAdd second.edgeCount dart.1, dart.2)) (hrow j)
  simpa only [j] using hsum.trans hcopy

private theorem unionRotation_row_natAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (row : Row second.edgeCount) (side : Bool)
    (hrow : ∀ j : Fin row.ports.length,
      secondRotation (row.ports.get j, side) = (row.nextPort j, side))
    (i : Fin (row.mapEdges (Fin.natAdd first.edgeCount)).ports.length) :
    unionRotation first second firstRotation secondRotation
      ((row.mapEdges (Fin.natAdd first.edgeCount)).ports.get i, side) =
      ((row.mapEdges (Fin.natAdd first.edgeCount)).nextPort i, side) := by
  let j := Fin.cast
    (Row.mapEdges_ports_length (Fin.natAdd first.edgeCount) row) i
  rw [Row.get_mapEdges, Row.nextPort_mapEdges]
  have hsum := unionRotation_natAdd first second firstRotation secondRotation
    (row.ports.get j, side)
  have hcopy := congrArg
    (fun dart : Dart second =>
      (Fin.natAdd first.edgeCount dart.1, dart.2)) (hrow j)
  simpa only [j] using hsum.trans hcopy

/-- Port order in a disjoint union is matched by independent rotations of
the two input codes. -/
theorem unionRotation_matches (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (hfirst : RotationMatches first firstRotation)
    (hsecond : RotationMatches second secondRotation) :
    RotationMatches (first.disjointUnion second)
      (unionRotation first second firstRotation secondRotation) := by
  constructor
  · intro row hrow i
    change row ∈ first.left.map
        (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.left.map
        (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact unionRotation_row_castAdd first second firstRotation secondRotation
        old false (hfirst.1 old hmem) i
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact unionRotation_row_natAdd first second firstRotation secondRotation
        old false (hsecond.1 old hmem) i
  · intro row hrow i
    change row ∈ first.right.map
        (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.right.map
        (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact unionRotation_row_castAdd first second firstRotation secondRotation
        old true (hfirst.2 old hmem) i
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact unionRotation_row_natAdd first second firstRotation secondRotation
        old true (hsecond.2 old hmem) i

/-- The union dart equivalence respects the fixed edge flip. -/
theorem unionDartEquiv_flip (first second : RawCode)
    (dart : Dart first ⊕ Dart second) :
    unionDartEquiv first second
      (Sum.map (flipDart (code := first))
        (flipDart (code := second)) dart) =
      flipDart (unionDartEquiv first second dart) := by
  rcases dart with dart | dart <;>
    rcases dart with ⟨edge, side⟩ <;>
    rfl

/-- The two-generator component system of a union is the disjoint sum of
the component systems of its inputs. -/
def unionSystemIsomorphism (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second)) :
    PermutationSystem.Isomorphism
      (PermutationSystem.sum
        (rawPermutationSystem first firstRotation)
        (rawPermutationSystem second secondRotation))
      (rawPermutationSystem (first.disjointUnion second)
        (unionRotation first second firstRotation secondRotation)) where
  pointEquiv := unionDartEquiv first second
  left_commutes := by
    intro dart
    rcases dart with dart | dart
    · simpa [PermutationSystem.sum, rawPermutationSystem] using
        (unionRotation_castAdd first second firstRotation secondRotation dart).symm
    · simpa [PermutationSystem.sum, rawPermutationSystem] using
        (unionRotation_natAdd first second firstRotation secondRotation dart).symm
  right_commutes := by
    intro dart
    simpa [PermutationSystem.sum, rawPermutationSystem, flipPerm] using
      unionDartEquiv_flip first second dart

/-- Edge-containing component counts add under the concrete disjoint union. -/
theorem componentCount_unionRotation (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second)) :
    componentCount (first.disjointUnion second)
        (unionRotation first second firstRotation secondRotation) =
      componentCount first firstRotation +
        componentCount second secondRotation := by
  calc
    componentCount (first.disjointUnion second)
        (unionRotation first second firstRotation secondRotation) =
      (rawPermutationSystem (first.disjointUnion second)
        (unionRotation first second firstRotation secondRotation)).componentCount :=
      (rawPermutationSystem_componentCount _ _).symm
    _ = (PermutationSystem.sum
        (rawPermutationSystem first firstRotation)
        (rawPermutationSystem second secondRotation)).componentCount :=
      (unionSystemIsomorphism first second firstRotation secondRotation).componentCount_eq.symm
    _ = (rawPermutationSystem first firstRotation).componentCount +
        (rawPermutationSystem second secondRotation).componentCount :=
      PermutationSystem.componentCount_sum _ _
    _ = componentCount first firstRotation +
        componentCount second secondRotation := by
      rw [rawPermutationSystem_componentCount,
        rawPermutationSystem_componentCount]

/-- Face successor on the union is the sum of the two old face successors. -/
theorem unionDartEquiv_facePerm (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (dart : Dart first ⊕ Dart second) :
    unionDartEquiv first second
      ((Equiv.Perm.sumCongr
        (facePerm first firstRotation)
        (facePerm second secondRotation)) dart) =
      facePerm (first.disjointUnion second)
        (unionRotation first second firstRotation secondRotation)
        (unionDartEquiv first second dart) := by
  rcases dart with dart | dart
  · change unionDartEquiv first second
        (Sum.inl (firstRotation (flipDart dart))) =
      unionRotation first second firstRotation secondRotation
        (unionDartEquiv first second (Sum.inl (flipDart dart)))
    exact (unionRotation_castAdd first second firstRotation secondRotation
      (flipDart dart)).symm
  · change unionDartEquiv first second
        (Sum.inr (secondRotation (flipDart dart))) =
      unionRotation first second firstRotation secondRotation
        (unionDartEquiv first second (Sum.inr (flipDart dart)))
    exact (unionRotation_natAdd first second firstRotation secondRotation
      (flipDart dart)).symm

/-- Face orbit counts add under disjoint union. -/
theorem orbitCount_face_unionRotation (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second)) :
    orbitCount (first.disjointUnion second)
        (facePerm (first.disjointUnion second)
          (unionRotation first second firstRotation secondRotation)) =
      orbitCount first (facePerm first firstRotation) +
        orbitCount second (facePerm second secondRotation) := by
  rw [rawOrbitCount_eq, rawOrbitCount_eq, rawOrbitCount_eq]
  rw [← Permutation.orbitCount_sumCongr
    (facePerm first firstRotation) (facePerm second secondRotation)]
  exact (Permutation.orbitCount_conj_equiv
    (unionDartEquiv first second)
    (unionDartEquiv_facePerm first second firstRotation secondRotation)).symm

/-- A disjoint union of planar bipartite input codes is planar, including
the empty-edge and isolated-vertex cases. -/
theorem isPlane_disjointUnion (first second : RawCode)
    (hfirst : first.IsPlane) (hsecond : second.IsPlane) :
    (first.disjointUnion second).IsPlane := by
  rcases hfirst with ⟨firstRotation, hfirstMatches, hfirstEuler⟩
  rcases hsecond with ⟨secondRotation, hsecondMatches, hsecondEuler⟩
  refine ⟨unionRotation first second firstRotation secondRotation,
    unionRotation_matches first second firstRotation secondRotation
      hfirstMatches hsecondMatches, ?_⟩
  rw [RawCode.activeVertexCount_disjointUnion,
    RawCode.disjointUnion_edgeCount,
    orbitCount_face_unionRotation,
    componentCount_unionRotation]
  push_cast
  omega

/-- The concrete disjoint union lifts to the actual input domain for a
fixed presented palette. -/
def planeInputDisjointUnion {d : ℕ} (P : Presentation d)
    (first second : PlaneInput P) : PlaneInput P :=
  ⟨first.val.disjointUnion second.val,
    RawCode.disjointUnion_wellFormed P.palette first.val second.val
      first.property.1 second.property.1,
    isPlane_disjointUnion first.val second.val
      first.property.2 second.property.2⟩

/-- Its exact value is the product of the two original instance values. -/
theorem holant_planeInputDisjointUnion {d : ℕ} (P : Presentation d)
    (first second : PlaneInput P) :
    holant P.palette (planeInputDisjointUnion P first second).val =
      holant P.palette first.val * holant P.palette second.val :=
  holant_disjointUnion P.palette first.val second.val

/-- The union query is at most quadratic in the combined lengths of its
two source query codes. -/
theorem encodePlaneInput_disjointUnion_length_le {d : ℕ}
    (P : Presentation d) (first second : PlaneInput P) :
    (encodePlaneInput P (planeInputDisjointUnion P first second)).length ≤
      2 * ((encodePlaneInput P first).length +
        (encodePlaneInput P second).length + 1) ^ 2 := by
  exact encodeRawCode_disjointUnion_length_le_quadratic
    P.palette first.val second.val first.property.1 second.property.1

end Undec.Core.Holant.Bridge
