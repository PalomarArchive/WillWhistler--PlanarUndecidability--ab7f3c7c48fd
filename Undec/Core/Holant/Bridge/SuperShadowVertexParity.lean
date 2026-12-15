module

public import Undec.Core.Holant.Bridge.SuperShadowVertexOrbit
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphParity

/-!
# Row parity as a vertex-incidence coordinate

The finite graph cycle-cut theorem uses the incidence matrix of the
rotation-system vertex orbits. The super-Holant even-flow space uses
one parity equation per displayed vertex row. These coordinates agree
under unit edge incidence.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Algorithm.Pfaffian
open scoped Classical

/-- Summing over positions at one row of a sigma port table is its
literal row-parity sum. -/
theorem sum_rowPort_at_row {e : ℕ}
    (rows : List (Row e)) (bits : Fin e → ZMod 2)
    (row : Fin rows.length) :
    (∑ position : RowPort rows,
      if position.1 = row then bits (edgeAt rows position) else 0) =
      rowParitySum (rows.get row) bits := by
  rw [Fintype.sum_sigma]
  change (∑ x : Fin rows.length,
      ∑ y : Fin (rows.get x).ports.length,
        if x = row then bits ((rows.get x).ports.get y) else 0) = _
  have hinner (x : Fin rows.length) :
      (∑ y : Fin (rows.get x).ports.length,
        if x = row then bits ((rows.get x).ports.get y) else 0) =
      if x = row then
        (∑ y : Fin (rows.get x).ports.length,
          bits ((rows.get x).ports.get y)) else 0 := by
    split_ifs <;> simp
  simp_rw [hinner]
  simp [rowParitySum]

/-- The incidence equation at a left vertex orbit is the parity
equation of that marked left row. -/
theorem edgeParityMap_leftRow (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (row : {i : Fin code.left.length //
      0 < (code.left.get i).ports.length}) :
    edgeParityMap
        (rowVertexSource (rawFlagSystem code rotation))
        (rowVertexTarget (rawFlagSystem code rotation)) bits
        ((rawVertexActiveRowEquiv code hleft hright rotation
          hrotation).symm (Sum.inl row)) =
      rowParitySum (code.left.get row.1) bits := by
  let equivalence := rawVertexActiveRowEquiv code hleft hright
    rotation hrotation
  let vertex := equivalence.symm (Sum.inl row)
  have hsource (edge : Fin code.edgeCount) :
      rowVertexSource (rawFlagSystem code rotation) edge = vertex ↔
        ((sidePortEquiv code.left hleft).symm edge).1 = row.1 := by
    constructor
    · intro h
      have hh := congrArg equivalence h
      rw [rawVertexActiveRowEquiv_source,
        Equiv.apply_symm_apply] at hh
      exact congrArg Subtype.val (Sum.inl.inj hh)
    · intro h
      apply equivalence.injective
      rw [rawVertexActiveRowEquiv_source,
        Equiv.apply_symm_apply]
      exact congrArg Sum.inl (Subtype.ext h)
  have htarget (edge : Fin code.edgeCount) :
      rowVertexTarget (rawFlagSystem code rotation) edge ≠
        vertex := by
    intro h
    have hh := congrArg equivalence h
    rw [rawVertexActiveRowEquiv_target,
      Equiv.apply_symm_apply] at hh
    exact Sum.inr_ne_inl hh
  change (∑ edge : Fin code.edgeCount,
    endpointIncidence
      (rowVertexSource (rawFlagSystem code rotation))
      (rowVertexTarget (rawFlagSystem code rotation))
      vertex edge * bits edge) = _
  calc
    (∑ edge : Fin code.edgeCount,
      endpointIncidence
        (rowVertexSource (rawFlagSystem code rotation))
        (rowVertexTarget (rawFlagSystem code rotation))
        vertex edge * bits edge) =
      ∑ edge : Fin code.edgeCount,
        if ((sidePortEquiv code.left hleft).symm edge).1 =
            row.1 then bits edge else 0 := by
          apply Finset.sum_congr rfl
          intro edge _
          simp [endpointIncidence, hsource edge,
            htarget edge]
    _ = ∑ position : RowPort code.left,
          if position.1 = row.1 then
            bits (edgeAt code.left position) else 0 := by
          symm
          apply Finset.sum_equiv
            (sidePortEquiv code.left hleft) (by simp)
          intro position _
          rw [Equiv.symm_apply_apply]
          rfl
    _ = rowParitySum (code.left.get row.1) bits :=
          sum_rowPort_at_row code.left bits row.1

/-- The incidence equation at a right vertex orbit is the parity
equation of that marked right row. -/
theorem edgeParityMap_rightRow (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (row : {i : Fin code.right.length //
      0 < (code.right.get i).ports.length}) :
    edgeParityMap
        (rowVertexSource (rawFlagSystem code rotation))
        (rowVertexTarget (rawFlagSystem code rotation)) bits
        ((rawVertexActiveRowEquiv code hleft hright rotation
          hrotation).symm (Sum.inr row)) =
      rowParitySum (code.right.get row.1) bits := by
  let equivalence := rawVertexActiveRowEquiv code hleft hright
    rotation hrotation
  let vertex := equivalence.symm (Sum.inr row)
  have hsource (edge : Fin code.edgeCount) :
      rowVertexSource (rawFlagSystem code rotation) edge ≠
        vertex := by
    intro h
    have hh := congrArg equivalence h
    rw [rawVertexActiveRowEquiv_source,
      Equiv.apply_symm_apply] at hh
    exact Sum.inl_ne_inr hh
  have htarget (edge : Fin code.edgeCount) :
      rowVertexTarget (rawFlagSystem code rotation) edge = vertex ↔
        ((sidePortEquiv code.right hright).symm edge).1 = row.1 := by
    constructor
    · intro h
      have hh := congrArg equivalence h
      rw [rawVertexActiveRowEquiv_target,
        Equiv.apply_symm_apply] at hh
      exact congrArg Subtype.val (Sum.inr.inj hh)
    · intro h
      apply equivalence.injective
      rw [rawVertexActiveRowEquiv_target,
        Equiv.apply_symm_apply]
      exact congrArg Sum.inr (Subtype.ext h)
  change (∑ edge : Fin code.edgeCount,
    endpointIncidence
      (rowVertexSource (rawFlagSystem code rotation))
      (rowVertexTarget (rawFlagSystem code rotation))
      vertex edge * bits edge) = _
  calc
    (∑ edge : Fin code.edgeCount,
      endpointIncidence
        (rowVertexSource (rawFlagSystem code rotation))
        (rowVertexTarget (rawFlagSystem code rotation))
        vertex edge * bits edge) =
      ∑ edge : Fin code.edgeCount,
        if ((sidePortEquiv code.right hright).symm edge).1 =
            row.1 then bits edge else 0 := by
          apply Finset.sum_congr rfl
          intro edge _
          simp [endpointIncidence, hsource edge,
            htarget edge]
    _ = ∑ position : RowPort code.right,
          if position.1 = row.1 then
            bits (edgeAt code.right position) else 0 := by
          symm
          apply Finset.sum_equiv
            (sidePortEquiv code.right hright) (by simp)
          intro position _
          rw [Equiv.symm_apply_apply]
          rfl
    _ = rowParitySum (code.right.get row.1) bits :=
          sum_rowPort_at_row code.right bits row.1

/-- The code's two families of even-row equations are exactly the
vertex-incidence kernel of its transported row/flag system. -/
theorem evenEdgeFlows_eq_vertexCycleKernel (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    evenEdgeFlows code =
      LinearMap.ker
        (edgeParityMap
          (rowVertexSource (rawFlagSystem code rotation))
          (rowVertexTarget (rawFlagSystem code rotation))) := by
  ext bits
  let equivalence := rawVertexActiveRowEquiv code hleft hright
    rotation hrotation
  constructor
  · intro hbits
    change edgeParityMap
      (rowVertexSource (rawFlagSystem code rotation))
      (rowVertexTarget (rawFlagSystem code rotation)) bits = 0
    funext vertex
    cases h : equivalence vertex with
    | inl row =>
        have hv : vertex = equivalence.symm (Sum.inl row) := by
          simpa using congrArg equivalence.symm h
        rw [hv, edgeParityMap_leftRow code hleft hright
          rotation hrotation bits row]
        exact hbits.1 _ (List.get_mem code.left row.1)
    | inr row =>
        have hv : vertex = equivalence.symm (Sum.inr row) := by
          simpa using congrArg equivalence.symm h
        rw [hv, edgeParityMap_rightRow code hleft hright
          rotation hrotation bits row]
        exact hbits.2 _ (List.get_mem code.right row.1)
  · intro hbits
    change edgeParityMap
      (rowVertexSource (rawFlagSystem code rotation))
      (rowVertexTarget (rawFlagSystem code rotation)) bits = 0 at hbits
    constructor
    · intro row hrow
      obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hrow
      by_cases hnonempty : 0 < (code.left.get index).ports.length
      · let active : {i : Fin code.left.length //
            0 < (code.left.get i).ports.length} :=
          ⟨index, hnonempty⟩
        have hcoord := congrFun hbits
          (equivalence.symm (Sum.inl active))
        rw [edgeParityMap_leftRow code hleft hright
          rotation hrotation bits active] at hcoord
        exact hcoord
      · have hempty : (code.left.get index).ports = [] := by
          exact List.length_eq_zero_iff.mp
            (Nat.eq_zero_of_not_pos hnonempty)
        rw [rowParitySum_eq_listSum, hempty]
        rfl
    · intro row hrow
      obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hrow
      by_cases hnonempty : 0 < (code.right.get index).ports.length
      · let active : {i : Fin code.right.length //
            0 < (code.right.get i).ports.length} :=
          ⟨index, hnonempty⟩
        have hcoord := congrFun hbits
          (equivalence.symm (Sum.inr active))
        rw [edgeParityMap_rightRow code hleft hright
          rotation hrotation bits active] at hcoord
        exact hcoord
      · have hempty : (code.right.get index).ports = [] := by
          exact List.length_eq_zero_iff.mp
            (Nat.eq_zero_of_not_pos hnonempty)
        rw [rowParitySum_eq_listSum, hempty]
        rfl

end Undec.Core.Holant.Bridge
