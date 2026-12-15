module

public import Undec.Core.Holant.Statement.Relabel
public import Undec.Core.Holant.Bridge.ChallengeSystem

/-!
# Edge relabeling and the statement's planar rotation system

A permutation of edge names conjugates the dart rotation, edge flip, and
face successor. It therefore preserves the Euler test used by `IsPlane`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

def renameDartEquiv (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    Dart code ≃ Dart (code.renameEdges rename) :=
  Equiv.prodCongr rename (Equiv.refl Bool)

@[simp] theorem renameDartEquiv_apply (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) (dart : Dart code) :
    renameDartEquiv code rename dart = (rename dart.1, dart.2) := rfl

def renameRotation (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) :
    Equiv.Perm (Dart (code.renameEdges rename)) :=
  transportPerm (renameDartEquiv code rename) rotation

@[simp] theorem renameRotation_apply (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    renameRotation code rename rotation
      (renameDartEquiv code rename dart) =
      renameDartEquiv code rename (rotation dart) := by
  simp only [renameRotation, transportPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply]

private theorem renameRotation_row (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code))
    (row : Row code.edgeCount) (side : Bool)
    (hrow : ∀ j : Fin row.ports.length,
      rotation (row.ports.get j, side) = (row.nextPort j, side))
    (i : Fin (row.mapEdges rename).ports.length) :
    renameRotation code rename rotation
      ((row.mapEdges rename).ports.get i, side) =
      ((row.mapEdges rename).nextPort i, side) := by
  let j := Fin.cast (Row.mapEdges_ports_length rename row) i
  rw [Row.get_mapEdges, Row.nextPort_mapEdges]
  have hconj := renameRotation_apply code rename rotation
    (row.ports.get j, side)
  have hcopy := congrArg (renameDartEquiv code rename) (hrow j)
  change renameRotation code rename rotation
      (renameDartEquiv code rename (row.ports.get j, side)) =
    renameDartEquiv code rename (row.nextPort j, side)
  exact hconj.trans hcopy

/-- The conjugated rotation matches every ordered port row of the renamed
code. -/
theorem renameRotation_matches (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    RotationMatches (code.renameEdges rename)
      (renameRotation code rename rotation) := by
  constructor
  · intro row hmem i
    change row ∈ code.left.map (Row.mapEdges rename) at hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact renameRotation_row code rename rotation old false
      (hrotation.1 old hold) i
  · intro row hmem i
    change row ∈ code.right.map (Row.mapEdges rename) at hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact renameRotation_row code rename rotation old true
      (hrotation.2 old hold) i

theorem renameDartEquiv_flip (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) (dart : Dart code) :
    renameDartEquiv code rename (flipDart dart) =
      flipDart (renameDartEquiv code rename dart) := by
  rcases dart with ⟨edge, side⟩
  cases side <;> rfl

/-- Edge-name permutation is an isomorphism of the two-generator
component systems. -/
def renameSystemIsomorphism (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem.Isomorphism
      (rawPermutationSystem code rotation)
      (rawPermutationSystem (code.renameEdges rename)
        (renameRotation code rename rotation)) where
  pointEquiv := renameDartEquiv code rename
  left_commutes := by
    intro dart
    exact (renameRotation_apply code rename rotation dart).symm
  right_commutes := by
    intro dart
    exact renameDartEquiv_flip code rename dart

theorem componentCount_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) :
    componentCount (code.renameEdges rename)
        (renameRotation code rename rotation) =
      componentCount code rotation := by
  calc
    componentCount (code.renameEdges rename)
        (renameRotation code rename rotation) =
      (rawPermutationSystem (code.renameEdges rename)
        (renameRotation code rename rotation)).componentCount :=
      (rawPermutationSystem_componentCount _ _).symm
    _ = (rawPermutationSystem code rotation).componentCount :=
      (renameSystemIsomorphism code rename rotation).componentCount_eq.symm
    _ = componentCount code rotation :=
      rawPermutationSystem_componentCount code rotation

theorem renameDartEquiv_facePerm (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    renameDartEquiv code rename (facePerm code rotation dart) =
      facePerm (code.renameEdges rename)
        (renameRotation code rename rotation)
        (renameDartEquiv code rename dart) := by
  calc
    renameDartEquiv code rename (facePerm code rotation dart) =
        renameDartEquiv code rename (rotation (flipDart dart)) := rfl
    _ = renameRotation code rename rotation
        (renameDartEquiv code rename (flipDart dart)) :=
      (renameRotation_apply code rename rotation (flipDart dart)).symm
    _ = facePerm (code.renameEdges rename)
        (renameRotation code rename rotation)
        (renameDartEquiv code rename dart) := by
      rw [renameDartEquiv_flip]
      rfl

theorem orbitCount_face_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (rotation : Equiv.Perm (Dart code)) :
    orbitCount (code.renameEdges rename)
        (facePerm (code.renameEdges rename)
          (renameRotation code rename rotation)) =
      orbitCount code (facePerm code rotation) := by
  rw [rawOrbitCount_eq, rawOrbitCount_eq]
  exact (Permutation.orbitCount_conj_equiv
    (renameDartEquiv code rename)
    (renameDartEquiv_facePerm code rename rotation)).symm

/-- Renaming every edge preserves the challenge's all-instance plane
predicate. -/
theorem isPlane_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (hplane : code.IsPlane) :
    (code.renameEdges rename).IsPlane := by
  rcases hplane with ⟨rotation, hmatches, heuler⟩
  refine ⟨renameRotation code rename rotation,
    renameRotation_matches code rename rotation hmatches, ?_⟩
  rw [RawCode.activeVertexCount_renameEdges,
    RawCode.renameEdges_edgeCount,
    orbitCount_face_renameEdges,
    componentCount_renameEdges]
  exact heuler

/-- Edge renaming acts on valid planar queries. -/
def planeInputRenameEdges {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) : PlaneInput P :=
  ⟨input.val.renameEdges rename,
    RawCode.renameEdges_wellFormed P.palette input.val rename
      input.property.1,
    isPlane_renameEdges input.val rename input.property.2⟩

@[simp] theorem planeInputRenameEdges_refl {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    planeInputRenameEdges P input
      (Equiv.refl (Fin input.val.edgeCount)) = input := by
  apply Subtype.ext
  exact RawCode.renameEdges_refl input.val

theorem planeInputRenameEdges_comp {d : ℕ}
    (P : Presentation d) (input : PlaneInput P)
    (first second : Equiv.Perm (Fin input.val.edgeCount)) :
    planeInputRenameEdges P (planeInputRenameEdges P input first) second =
      planeInputRenameEdges P input (first.trans second) := by
  apply Subtype.ext
  exact RawCode.renameEdges_comp input.val first second

@[simp] theorem planeInputRenameEdges_symm {d : ℕ}
    (P : Presentation d) (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    planeInputRenameEdges P (planeInputRenameEdges P input rename)
      rename.symm = input := by
  apply Subtype.ext
  exact RawCode.renameEdges_symm input.val rename

theorem holant_planeInputRenameEdges {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    holant P.palette (planeInputRenameEdges P input rename).val =
      holant P.palette input.val :=
  holant_renameEdges P.palette input.val rename

theorem encodePlaneInput_renameEdges_length_le {d : ℕ}
    (P : Presentation d) (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    (encodePlaneInput P (planeInputRenameEdges P input rename)).length ≤
      2 * ((encodePlaneInput P input).length + 1) ^ 2 := by
  exact encodeRawCode_renameEdges_length_le_quadratic
    P.palette input.val rename input.property.1

end Undec.Core.Holant.Bridge
