module

public import Undec.Core.Holant.Bridge.ChallengeComponents
public import Undec.Core.Holant.Bridge.ChallengeSemantics
public import Undec.Core.Holant.Problem.UnitIncidence
public import Undec.Core.Holant.Source.PermutationSigmaOrbit
public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Encoding.FiniteInverse

/-!
# Nonempty rows and rotation orbits

A well-formed bipartite code uses each edge exactly once on each side.
Consequently, an edge label on either side identifies a unique ordered
row-port position. Rotation of those positions is fibrewise `finRotate`.
This module connects that intrinsic row rotation to the dart permutation
specified by `RotationMatches`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

/-- Ordered row-port positions on one side of an input code. -/
abbrev RowPort {e : ℕ} (rows : List (Row e)) :=
  Σ i : Fin rows.length, Fin (rows.get i).ports.length

/-- The edge named by a row-port position. -/
def edgeAt {e : ℕ} (rows : List (Row e)) : RowPort rows → Fin e
  | ⟨i, j⟩ => (rows.get i).ports.get j

/-- Unit incidence makes the ordered row-port table a bijective numbering
of the edge set on that side. -/
theorem edgeAt_bijective {e : ℕ} (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    Function.Bijective (edgeAt rows) := by
  change Function.Bijective (Undec.Core.Holant.Problem.EdgeCSP.portIncidenceMap
    (fun i : Fin rows.length => (rows.get i).ports.length)
    (fun i j => (rows.get i).ports.get j))
  apply Undec.Core.Holant.Problem.EdgeCSP.portIncidenceMap_bijective_of_hasDegree_one
  intro edge
  exact (incidenceDegree_rows rows edge).trans (hcount edge)

/-- Explicit enumeration of all row-port positions. -/
def rowPortCandidates {e : ℕ} (rows : List (Row e)) :
    List (RowPort rows) :=
  (List.ofFn fun i : Fin rows.length =>
    List.ofFn fun j : Fin (rows.get i).ports.length =>
      (⟨i, j⟩ : RowPort rows)).flatten

theorem mem_rowPortCandidates {e : ℕ} (rows : List (Row e))
    (position : RowPort rows) :
    position ∈ rowPortCandidates rows := by
  rcases position with ⟨i, j⟩
  simp [rowPortCandidates]

/-- The unique ordered port on this side of an edge, found by finite list
search. -/
def sidePortEquiv {e : ℕ} (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    RowPort rows ≃ Fin e :=
  listEquivOfBijective (rowPortCandidates rows)
    (mem_rowPortCandidates rows) (edgeAt rows)
    (edgeAt_bijective rows hcount)

/-- Advance one position within its row, wrapping at the last port. -/
def rotateRowPorts {e : ℕ} (rows : List (Row e)) :
    Equiv.Perm (RowPort rows) :=
  Equiv.Perm.sigmaCongrRight (fun i => finRotate (rows.get i).ports.length)

theorem edgeAt_rotateRowPorts {e : ℕ} (rows : List (Row e))
    (position : RowPort rows) :
    edgeAt rows (rotateRowPorts rows position) =
      (rows.get position.1).nextPort position.2 := by
  rcases position with ⟨i, j⟩
  change (rows.get i).ports.get (finRotate _ j) =
    (rows.get i).ports.get ⟨(j.val + 1) % (rows.get i).ports.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  congr 1
  ext
  simp [finRotate_apply, Fin.add_def]

/-- `RotationMatches` agrees with row-port rotation on the left side. -/
theorem rotation_left_port (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (position : RowPort code.left) :
    rotation (edgeAt code.left position, false) =
      (edgeAt code.left (rotateRowPorts code.left position), false) := by
  rcases position with ⟨i, j⟩
  have h := hrotation.1 (code.left.get i) (List.get_mem code.left i) j
  rw [edgeAt_rotateRowPorts]
  exact h

/-- `RotationMatches` agrees with row-port rotation on the right side. -/
theorem rotation_right_port (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (position : RowPort code.right) :
    rotation (edgeAt code.right position, true) =
      (edgeAt code.right (rotateRowPorts code.right position), true) := by
  rcases position with ⟨i, j⟩
  have h := hrotation.2 (code.right.get i) (List.get_mem code.right i) j
  rw [edgeAt_rotateRowPorts]
  exact h

/-- The orbits of cyclic row-port rotation are precisely the indices of
nonempty rows. Distinct rows remain distinct even when their data agree. -/
noncomputable def rowOrbitEquiv {e : ℕ} (rows : List (Row e)) :
    Permutation.OrbitQuotient (rotateRowPorts rows) ≃
      {i : Fin rows.length // 0 < (rows.get i).ports.length} where
  toFun := Quotient.lift
    (fun position : RowPort rows =>
      ⟨position.1, Nat.zero_lt_of_lt position.2.isLt⟩)
    (by
      intro first second hsame
      apply Subtype.ext
      exact Permutation.sigmaCongrRight_fst_eq_of_sameCycle
        (fun i => finRotate (rows.get i).ports.length) first second hsame)
  invFun := fun i => ⟦⟨i.1, ⟨0, i.2⟩⟩⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    rintro ⟨i, j⟩
    apply Quotient.sound
    change (rotateRowPorts rows).SameCycle
      ⟨i, ⟨0, Nat.zero_lt_of_lt j.isLt⟩⟩ ⟨i, j⟩
    exact Permutation.sameCycle_sigmaCongrRight_of_sameFiber
      (fun i => finRotate (rows.get i).ports.length)
      i ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j
      (Permutation.finRotate_sameCycle _ j)
  right_inv := by
    rintro ⟨i, hi⟩
    rfl

/-- Counting active row indices agrees with filtering the ordered row list. -/
theorem card_active_row_indices {e : ℕ} (rows : List (Row e)) :
    Fintype.card {i : Fin rows.length // 0 < (rows.get i).ports.length} =
      (rows.filter (fun row => !row.ports.isEmpty)).length := by
  classical
  calc
    Fintype.card {i : Fin rows.length // 0 < (rows.get i).ports.length} =
        ∑ i : Fin rows.length,
          if 0 < (rows.get i).ports.length then 1 else 0 := by
      simp only [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    _ = (rows.map (fun row => if 0 < row.ports.length then 1 else 0)).sum := by
      rw [← Fin.sum_ofFn]
      congr 1
      calc
        List.ofFn (fun i : Fin rows.length =>
            if 0 < (rows.get i).ports.length then 1 else 0) =
            (List.ofFn rows.get).map
              (fun row => if 0 < row.ports.length then 1 else 0) := by
          rw [List.map_ofFn]
          rfl
        _ = _ := by rw [List.ofFn_get]
    _ = (rows.filter (fun row => !row.ports.isEmpty)).length := by
      induction rows with
      | nil => rfl
      | cons row tail ih =>
        cases hports : row.ports with
        | nil => simp [hports, ih]
        | cons edge rest => simp [hports, ih, Nat.add_comm]

/-- Exactly one cyclic row-port orbit comes from each nonempty row. -/
theorem orbitCount_rotateRowPorts {e : ℕ} (rows : List (Row e)) :
    Permutation.orbitCount (rotateRowPorts rows) =
      (rows.filter (fun row => !row.ports.isEmpty)).length := by
  classical
  rw [← Permutation.card_orbitQuotient (rotateRowPorts rows),
    Nat.card_congr (rowOrbitEquiv rows), Nat.card_eq_fintype_card,
    card_active_row_indices]

/-- The two unit-incidence port tables enumerate all left and right darts. -/
def portsDartEquiv (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (RowPort code.left ⊕ RowPort code.right) ≃ Dart code :=
  (Equiv.sumCongr (sidePortEquiv code.left hleft)
    (sidePortEquiv code.right hright)).trans
    ((Equiv.boolProdEquivSum (Fin code.edgeCount)).symm.trans
      (Equiv.prodComm Bool (Fin code.edgeCount)))

@[simp] theorem portsDartEquiv_inl (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.left) :
    portsDartEquiv code hleft hright (Sum.inl position) =
      (edgeAt code.left position, false) := rfl

@[simp] theorem portsDartEquiv_inr (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.right) :
    portsDartEquiv code hleft hright (Sum.inr position) =
      (edgeAt code.right position, true) := rfl

/-- A matching dart rotation is the disjoint union of cyclic rotations at
ordered rows, after the unique incidence relabelling. -/
theorem portsDartEquiv_intertwines (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (position : RowPort code.left ⊕ RowPort code.right) :
    portsDartEquiv code hleft hright
      (Equiv.Perm.sumCongr (rotateRowPorts code.left)
        (rotateRowPorts code.right) position) =
      rotation (portsDartEquiv code hleft hright position) := by
  cases position with
  | inl position =>
      simpa using (rotation_left_port code rotation hrotation position).symm
  | inr position =>
      simpa using (rotation_right_port code rotation hrotation position).symm

/-- The rotation determined by a code's ordered rows, when every edge
occurs exactly once on each side. -/
noncomputable def canonicalRotation (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    Equiv.Perm (Dart code) :=
  transportPerm (portsDartEquiv code hleft hright)
    (Equiv.Perm.sumCongr (rotateRowPorts code.left)
      (rotateRowPorts code.right))

/-- The canonical rotation really advances around every ordered row. -/
theorem canonicalRotation_matches (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    RotationMatches code (canonicalRotation code hleft hright) := by
  constructor
  · intro row hrow j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    have h :
        canonicalRotation code hleft hright
          (portsDartEquiv code hleft hright (Sum.inl ⟨i, j⟩)) =
        portsDartEquiv code hleft hright
          (Sum.inl (rotateRowPorts code.left ⟨i, j⟩)) := by
      change portsDartEquiv code hleft hright
        ((Equiv.Perm.sumCongr (rotateRowPorts code.left)
          (rotateRowPorts code.right))
          ((portsDartEquiv code hleft hright).symm
            (portsDartEquiv code hleft hright (Sum.inl ⟨i, j⟩)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [portsDartEquiv_inl, portsDartEquiv_inl,
      edgeAt_rotateRowPorts] at h
    exact h
  · intro row hrow j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    have h :
        canonicalRotation code hleft hright
          (portsDartEquiv code hleft hright (Sum.inr ⟨i, j⟩)) =
        portsDartEquiv code hleft hright
          (Sum.inr (rotateRowPorts code.right ⟨i, j⟩)) := by
      change portsDartEquiv code hleft hright
        ((Equiv.Perm.sumCongr (rotateRowPorts code.left)
          (rotateRowPorts code.right))
          ((portsDartEquiv code hleft hright).symm
            (portsDartEquiv code hleft hright (Sum.inr ⟨i, j⟩)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [portsDartEquiv_inr, portsDartEquiv_inr,
      edgeAt_rotateRowPorts] at h
    exact h

/-- Unit incidence makes a row-matching rotation unique. -/
theorem rotationMatches_unique (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    rotation = canonicalRotation code hleft hright := by
  apply Equiv.ext
  intro dart
  let E := portsDartEquiv code hleft hright
  have h := portsDartEquiv_intertwines code rotation
    hrotation hleft hright (E.symm dart)
  simpa [canonicalRotation, transportPerm, E] using h.symm

/-- For a well-formed code, rotation orbits count precisely the vertices
that have at least one incident edge. -/
theorem toMapCode_vertexCount_of_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : RawCode) (hwell : code.WellFormed palette)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    (toMapCode code rotation).vertexCount = activeVertexCount code := by
  classical
  have hleft := hwell.2.2.1
  have hright := hwell.2.2.2
  calc
    (toMapCode code rotation).vertexCount =
        Permutation.orbitCount
          (transportPerm (dartEquiv code) rotation) := by
      unfold MapCode.vertexCount
      exact Permutation.countOrbits_eq_orbitCount
        (transportPerm (dartEquiv code) rotation)
        (toMapCode code rotation).rotation (by intro dart; rfl)
    _ = Permutation.orbitCount rotation := by
      symm
      apply Permutation.orbitCount_conj_equiv (dartEquiv code)
      intro dart
      simp [transportPerm]
    _ = Permutation.orbitCount
          (Equiv.Perm.sumCongr (rotateRowPorts code.left)
            (rotateRowPorts code.right)) := by
      symm
      apply Permutation.orbitCount_conj_equiv
        (portsDartEquiv code hleft hright)
      exact portsDartEquiv_intertwines code rotation
        hrotation hleft hright
    _ = Permutation.orbitCount (rotateRowPorts code.left) +
          Permutation.orbitCount (rotateRowPorts code.right) := by
      exact Permutation.orbitCount_sumCongr _ _
    _ = activeVertexCount code := by
      rw [orbitCount_rotateRowPorts, orbitCount_rotateRowPorts]
      rfl

/-- On valid incidence data, the challenge's plane predicate is exactly
planarity of the transported combinatorial map. -/
theorem isPlane_iff_exists_mapIsPlanar_of_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : RawCode) (hwell : code.WellFormed palette) :
    code.IsPlane ↔
      ∃ rotation : Equiv.Perm (Dart code),
        RotationMatches code rotation ∧
        (toMapCode code rotation).IsPlanar := by
  apply isPlane_iff_exists_mapIsPlanar_of_vertexCount code
  intro rotation hrotation
  exact toMapCode_vertexCount_of_wellFormed
    palette code hwell rotation hrotation

/-- The existential plane witness is uniquely determined by the code's
port orders, so planarity can be checked on its canonical map. -/
theorem isPlane_iff_canonicalMapIsPlanar_of_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : RawCode) (hwell : code.WellFormed palette) :
    code.IsPlane ↔
      (toMapCode code
        (canonicalRotation code hwell.2.2.1 hwell.2.2.2)).IsPlanar := by
  rw [isPlane_iff_exists_mapIsPlanar_of_wellFormed palette code hwell]
  constructor
  · rintro ⟨rotation, hrotation, hplanar⟩
    rwa [rotationMatches_unique code hwell.2.2.1 hwell.2.2.2
      rotation hrotation] at hplanar
  · intro hplanar
    exact ⟨_, canonicalRotation_matches code hwell.2.2.1
      hwell.2.2.2, hplanar⟩

end Undec.Core.Holant.Bridge
