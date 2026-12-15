module

public import Undec.Core.Holant.Problem.PottsMedialRawTypedIsomorphism
public import Undec.Core.Holant.Bridge.ChallengeOrbit
public import Undec.Core.Holant.Bridge.ChallengeComponents
public import Mathlib.Tactic

/-!
# Official planar medial raw code

The typed width-u Euler certificate is transported through the
proved row/flag isomorphism to the exact `Statement.RawCode` emitted
by the medial writer. Its canonical row rotation witnesses the
challenge's public plane predicate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge

private theorem statementOrbitCount_eq_perm
    (code : RawCode) (perm : Equiv.Perm (Dart code)) :
    Undec.Core.Holant.Statement.orbitCount code perm =
      Undec.Core.Holant.Source.Permutation.orbitCount perm := by
  have hnumeric := countOrbits_dartEquiv code perm
  have hbridge := countOrbits_eq_orbitCount
    (transportPerm (dartEquiv code) perm)
    (transportPerm (dartEquiv code) perm)
    (by intro dart; rfl)
  have hconj := orbitCount_conj_equiv
    (dartEquiv code)
    (by
      intro dart
      simp [transportPerm] :
      ∀ dart : Dart code,
        dartEquiv code (perm dart) =
          transportPerm (dartEquiv code) perm
            (dartEquiv code dart))
  omega

private theorem rawFaceOrbitCount_eq_typed
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    Undec.Core.Holant.Statement.orbitCount
        (rawCode P u R input)
        (facePerm (rawCode P u R input) (rawRotation P u R input)) =
      Undec.Core.Holant.Source.Permutation.orbitCount
        ((cableBipartiteSystem input.val input.property.1 u).left *
          (cableBipartiteSystem input.val input.property.1 u).right) := by
  let iso := rawSystemIsomorphism P u R input
  have hconj := orbitCount_conj_equiv iso.pointEquiv
    (by
      intro dart
      simp [Equiv.Perm.mul_apply,
        iso.left_commutes, iso.right_commutes] :
      ∀ dart : Dart (rawCode P u R input),
        iso.pointEquiv
          (((rawSystem P u R input).left *
            (rawSystem P u R input).right) dart) =
          ((cableBipartiteSystem input.val input.property.1 u).left *
            (cableBipartiteSystem input.val input.property.1 u).right)
              (iso.pointEquiv dart))
  rw [statementOrbitCount_eq_perm]
  change orbitCount
      ((rawSystem P u R input).left *
        (rawSystem P u R input).right) = _
  exact hconj

private theorem rawComponentCount_eq_typed
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    Undec.Core.Holant.Statement.componentCount
        (rawCode P u R input) (rawRotation P u R input) =
      (cableBipartiteSystem input.val input.property.1 u).componentCount := by
  let code := rawCode P u R input
  let rotation := rawRotation P u R input
  let rawToMap : PermutationSystem.Isomorphism
      (rawSystem P u R input)
      (rawMapSystem code rotation) := {
    pointEquiv := dartEquiv code
    left_commutes := by
      intro dart
      change dartEquiv code (rawRotation P u R input dart) =
        transportPerm (dartEquiv code) (rawRotation P u R input)
          (dartEquiv code dart)
      simp [transportPerm]
    right_commutes := by
      intro dart
      change dartEquiv code (flipPerm code dart) =
        transportPerm (dartEquiv code) (flipPerm code)
          (dartEquiv code dart)
      simp [transportPerm] }
  calc
    _ = (toMapCode code rotation).componentCount :=
      (toMapCode_componentCount code rotation).symm
    _ = (rawMapSystem code rotation).componentCount := by
      rw [rawMapSystem_eq_componentPermutationSystem]
      exact (MapCode.componentPermutationSystem_componentCount
        (toMapCode code rotation)
        (toMapCode_wellFormed code rotation)).symm
    _ = (rawSystem P u R input).componentCount :=
      rawToMap.componentCount_eq.symm
    _ = _ := (rawSystemIsomorphism P u R input).componentCount_eq

private theorem rowsFromEquiv_activeLength
    {m k n : ℕ} (label : ℕ)
    (ports : Fin m × Fin k ≃ Fin n) (hk : 0 < k) :
    ((rowsFromEquiv label ports).filter
      (fun row => !row.ports.isEmpty)).length = m := by
  have hkeep : (rowsFromEquiv label ports).filter
      (fun row => !row.ports.isEmpty) =
        rowsFromEquiv label ports := by
    apply List.filter_eq_self.mpr
    intro row hrow
    have hlen := rowsFromEquiv_ports_length label ports row hrow
    have hnonempty : row.ports ≠ [] := by
      intro hempty
      have hzero : row.ports.length = 0 := by rw [hempty]; rfl
      omega
    simp [hnonempty]
  rw [hkeep, rowsFromEquiv_length]

private theorem rawActiveVertexCount
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    activeVertexCount (rawCode P u R input) =
      input.val.edgeCount + input.val.dartCount * u := by
  change
    ((rowsFromEquiv R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u)).filter
        (fun row => !row.ports.isEmpty)).length +
    ((rowsFromEquiv R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u)).filter
        (fun row => !row.ports.isEmpty)).length = _
  have hu := R.positiveWidth
  rw [rowsFromEquiv_activeLength _ _ (by omega),
    rowsFromEquiv_activeLength _ _ (by omega)]

/-- The exact numeric site/turn code is an official planar
bipartite Holant instance at every positive cable width. -/
theorem rawCode_isPlane
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (rawCode P u R input).IsPlane := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero R.positiveWidth.ne'
  refine ⟨rawRotation P (n + 1) R input,
    rawRotation_matches P (n + 1) R input, ?_⟩
  have hactive := rawActiveVertexCount P (n + 1) R input
  have hfaces := rawFaceOrbitCount_eq_typed P (n + 1) R input
  have hcomponents := rawComponentCount_eq_typed P (n + 1) R input
  have htyped := cableBipartiteSystem_euler_eq_two
    input.val input.property n
  have hone := cableBipartiteSystem_componentCount_eq_one
    input.val input.property (n + 1) (by omega)
  change
    (activeVertexCount (rawCode P (n + 1) R input) : ℤ) -
      (((input.val.dartCount * 2) * (n + 1) : ℕ) : ℤ) +
      (Undec.Core.Holant.Statement.orbitCount
        (rawCode P (n + 1) R input)
        (facePerm (rawCode P (n + 1) R input)
          (rawRotation P (n + 1) R input)) : ℤ) =
      2 * (Undec.Core.Holant.Statement.componentCount
        (rawCode P (n + 1) R input)
        (rawRotation P (n + 1) R input) : ℤ)
  rw [hactive, hfaces, hcomponents, hone]
  have hvertex := cableSiteRotation_orbitCount
    input.val input.property.1 (n + 1) (by omega)
  have hturn := cableTurnRotation_orbitCount
    input.val input.property.1 (n + 1)
  have hsum :
      orbitCount
          (cableBipartiteSystem input.val input.property.1
            (n + 1)).left =
        input.val.edgeCount + input.val.dartCount * (n + 1) := by
    rw [show orbitCount
        (cableBipartiteSystem input.val input.property.1
          (n + 1)).left =
        orbitCount (cableSiteRotation input.val input.property.1
          (n + 1)) +
        orbitCount (cableTurnRotation input.val input.property.1
          (n + 1)) from orbitCount_sumCongr _ _]
    omega
  rw [hsum] at htyped
  simpa using htyped

end Undec.Core.Holant.Problem.PottsMedial
