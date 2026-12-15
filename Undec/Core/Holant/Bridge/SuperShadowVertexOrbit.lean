module

public import Undec.Core.Holant.Bridge.SuperShadowRawFlagSystem
public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Vertex orbits of a well-formed bipartite code

Every nonempty marked row gives one vertex orbit of the transported
row/flag system. This is the finite quotient used to compare the
row-local even-flow equations with the incidence matrix of the
cycle-cut theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Source Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Transport vertex orbits from Boolean darts to `Fin 2` flags. -/
def rawVertexFlagOrbitEquiv (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    OrbitQuotient rotation ≃
      OrbitQuotient (rawFlagSystem code rotation).left :=
  Quotient.congr (rawFlagEquiv code)
    (fun first second =>
      sameCycle_congr (rawFlagEquiv code)
        (fun dart => (rawFlagSystem_rotation code rotation dart).symm)
        first second)

@[simp] theorem rawVertexFlagOrbitEquiv_mk (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (dart : Dart code) :
    rawVertexFlagOrbitEquiv code rotation
        (⟦dart⟧ : OrbitQuotient rotation) =
      (⟦rawFlagEquiv code dart⟧ :
        OrbitQuotient (rawFlagSystem code rotation).left) := rfl

/-- Transport vertex orbits from ordered row ports to the code's
Boolean darts. -/
def rowPortVertexOrbitEquiv (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    OrbitQuotient
        (Equiv.Perm.sumCongr (rotateRowPorts code.left)
          (rotateRowPorts code.right)) ≃
      OrbitQuotient rotation :=
  Quotient.congr (portsDartEquiv code hleft hright)
    (fun first second =>
      sameCycle_congr (portsDartEquiv code hleft hright)
        (portsDartEquiv_intertwines code rotation hrotation
          hleft hright) first second)

@[simp] theorem rowPortVertexOrbitEquiv_mk (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (position : RowPort code.left ⊕ RowPort code.right) :
    rowPortVertexOrbitEquiv code hleft hright rotation hrotation
      (⟦position⟧ : OrbitQuotient
        (Equiv.Perm.sumCongr (rotateRowPorts code.left)
          (rotateRowPorts code.right))) =
      (⟦portsDartEquiv code hleft hright position⟧ :
        OrbitQuotient rotation) := rfl

/-- A vertex orbit is the index of exactly one nonempty left or right
row. -/
def rawVertexActiveRowEquiv (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    OrbitQuotient (rawFlagSystem code rotation).left ≃
      {i : Fin code.left.length //
        0 < (code.left.get i).ports.length} ⊕
      {i : Fin code.right.length //
        0 < (code.right.get i).ports.length} :=
  (rawVertexFlagOrbitEquiv code rotation).symm |>.trans
    ((rowPortVertexOrbitEquiv code hleft hright rotation
      hrotation).symm |>.trans
        ((sumOrbitQuotientEquiv
          (rotateRowPorts code.left)
          (rotateRowPorts code.right)).trans
            (Equiv.sumCongr
              (rowOrbitEquiv code.left)
              (rowOrbitEquiv code.right))))

@[simp] theorem rawVertexActiveRowEquiv_left_port
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (position : RowPort code.left) :
    rawVertexActiveRowEquiv code hleft hright rotation hrotation
        (rowVertexSource (rawFlagSystem code rotation)
          (edgeAt code.left position)) =
      Sum.inl ⟨position.1,
        Nat.zero_lt_of_lt position.2.isLt⟩ := by
  have hflag :
      rowVertexSource (rawFlagSystem code rotation)
          (edgeAt code.left position) =
        rawVertexFlagOrbitEquiv code rotation
          (⟦(edgeAt code.left position, false)⟧ :
            OrbitQuotient rotation) := by
    simpa [rowVertexSource, vertexOrbitOfDart] using
      (rawVertexFlagOrbitEquiv_mk code rotation
        (edgeAt code.left position, false)).symm
  rw [hflag]
  have hport :
      (⟦(edgeAt code.left position, false)⟧ :
        OrbitQuotient rotation) =
      rowPortVertexOrbitEquiv code hleft hright
        rotation hrotation
        (⟦Sum.inl position⟧ : OrbitQuotient
          (Equiv.Perm.sumCongr (rotateRowPorts code.left)
            (rotateRowPorts code.right))) := by
    simpa using
      (rowPortVertexOrbitEquiv_mk code hleft hright
        rotation hrotation (Sum.inl position)).symm
  rw [hport]
  simp only [rawVertexActiveRowEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp] theorem rawVertexActiveRowEquiv_source
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    rawVertexActiveRowEquiv code hleft hright rotation hrotation
        (rowVertexSource (rawFlagSystem code rotation) edge) =
      Sum.inl ⟨((sidePortEquiv code.left hleft).symm edge).1,
        Nat.zero_lt_of_lt
          ((sidePortEquiv code.left hleft).symm edge).2.isLt⟩ := by
  let position := (sidePortEquiv code.left hleft).symm edge
  have hedge : edgeAt code.left position = edge :=
    (sidePortEquiv code.left hleft).apply_symm_apply edge
  change rawVertexActiveRowEquiv code hleft hright rotation hrotation
      (rowVertexSource (rawFlagSystem code rotation) edge) =
    Sum.inl ⟨position.1, Nat.zero_lt_of_lt position.2.isLt⟩
  rw [← hedge]
  exact rawVertexActiveRowEquiv_left_port
    code hleft hright rotation hrotation position

@[simp] theorem rawVertexActiveRowEquiv_right_port
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (position : RowPort code.right) :
    rawVertexActiveRowEquiv code hleft hright rotation hrotation
        (rowVertexTarget (rawFlagSystem code rotation)
          (edgeAt code.right position)) =
      Sum.inr ⟨position.1,
        Nat.zero_lt_of_lt position.2.isLt⟩ := by
  have hflag :
      rowVertexTarget (rawFlagSystem code rotation)
          (edgeAt code.right position) =
        rawVertexFlagOrbitEquiv code rotation
          (⟦(edgeAt code.right position, true)⟧ :
            OrbitQuotient rotation) := by
    simpa [rowVertexTarget, vertexOrbitOfDart] using
      (rawVertexFlagOrbitEquiv_mk code rotation
        (edgeAt code.right position, true)).symm
  rw [hflag]
  have hport :
      (⟦(edgeAt code.right position, true)⟧ :
        OrbitQuotient rotation) =
      rowPortVertexOrbitEquiv code hleft hright
        rotation hrotation
        (⟦Sum.inr position⟧ : OrbitQuotient
          (Equiv.Perm.sumCongr (rotateRowPorts code.left)
            (rotateRowPorts code.right))) := by
    simpa using
      (rowPortVertexOrbitEquiv_mk code hleft hright
        rotation hrotation (Sum.inr position)).symm
  rw [hport]
  simp only [rawVertexActiveRowEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp] theorem rawVertexActiveRowEquiv_target
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    rawVertexActiveRowEquiv code hleft hright rotation hrotation
        (rowVertexTarget (rawFlagSystem code rotation) edge) =
      Sum.inr ⟨((sidePortEquiv code.right hright).symm edge).1,
        Nat.zero_lt_of_lt
          ((sidePortEquiv code.right hright).symm edge).2.isLt⟩ := by
  let position := (sidePortEquiv code.right hright).symm edge
  have hedge : edgeAt code.right position = edge :=
    (sidePortEquiv code.right hright).apply_symm_apply edge
  change rawVertexActiveRowEquiv code hleft hright rotation hrotation
      (rowVertexTarget (rawFlagSystem code rotation) edge) =
    Sum.inr ⟨position.1, Nat.zero_lt_of_lt position.2.isLt⟩
  rw [← hedge]
  exact rawVertexActiveRowEquiv_right_port
    code hleft hright rotation hrotation position

end
end Undec.Core.Holant.Bridge
