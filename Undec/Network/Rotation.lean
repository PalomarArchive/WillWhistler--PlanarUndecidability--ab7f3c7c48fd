module

public import Undec.Statement.Planarity
public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Undec.Core.Holant.Source.OrientedCyclePairing

/-! The rotation system of an open or closed network code. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant
open Undec.Core.Holant.Source (MapCode)

namespace Code

variable (c : Code) {K : Type} {d : ℕ} {p : Palette K d}

/-- Number a dart by its edge and side. -/
def dartNumber : Dart c ≃ Fin (c.edgeCount * 2) := Bridge.dartEquiv c.toHolant

/-- Tag the ports of an internal row with its side and number the resulting darts. -/
def numberedRow (side : Bool) (row : Row c.edgeCount) :
    Statement.Row (c.edgeCount * 2) :=
  ⟨row.label, row.ports.map fun edge => c.dartNumber (edge, side)⟩

/-- Collect the boundary darts in the order used by the rotation. -/
def boundaryRow : Statement.Row (c.edgeCount * 2) :=
  ⟨0, c.legs.reverse.map c.dartNumber⟩

/-- Ordered dart lists for the vertices, including the boundary with its reversed order. -/
def rotationRows : List (Statement.Row (c.edgeCount * 2)) :=
  c.left.map (c.numberedRow false) ++ c.right.map (c.numberedRow true) ++ [c.boundaryRow]

private theorem sidePorts_rotationRows :
    Statement.sidePorts c.rotationRows =
      (((sidePorts c.left).map (fun e => (e, false))) ++
        ((sidePorts c.right).map (fun e => (e, true))) ++ c.legs.reverse).map c.dartNumber := by
  simp [rotationRows, Statement.sidePorts, sidePorts, numberedRow, boundaryRow,
    List.flatMap_map, List.map_flatMap]
  rfl

private theorem count_tagged {e : ℕ} (ports : List (Fin e)) (edge : Fin e)
    (tag side : Bool) : (ports.map fun k => (k, tag)).count (edge, side) =
      if tag = side then ports.count edge else 0 := by
  by_cases h : tag = side
  · subst side
    rw [ite_eq_left rfl]
    exact List.count_map_of_injective ports (fun k => (k, tag))
      (fun _ _ heq => congrArg Prod.fst heq) edge
  · rw [ite_eq_right h]
    exact List.count_eq_zero_of_not_mem (by
      rintro hmem
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
      exact h (congrArg Prod.snd heq))

private theorem rotationRows_count (h : c.WellFormed p) (number : Fin (c.edgeCount * 2)) :
    (Statement.sidePorts c.rotationRows).count number = 1 := by
  obtain ⟨⟨edge, side⟩, rfl⟩ := c.dartNumber.surjective number
  rw [sidePorts_rotationRows, List.count_map_of_injective _ _ c.dartNumber.injective]
  cases side
  · simpa [List.count_append, count_tagged] using (h.2.2 edge).1
  · simpa [List.count_append, count_tagged] using (h.2.2 edge).2.1

/-- Identify each port position with its unique numbered dart. -/
def portNumberEquiv (h : c.WellFormed p) :
    Bridge.RowPort c.rotationRows ≃ Fin (c.edgeCount * 2) :=
  Bridge.sidePortEquiv c.rotationRows (by exact c.rotationRows_count h)

/-- The permutation determined by the internal ports and the boundary order. -/
def canonicalRotation (h : c.WellFormed p) : Equiv.Perm (Dart c) :=
  Bridge.transportPerm ((c.portNumberEquiv h).trans c.dartNumber.symm)
    (Bridge.rotateRowPorts c.rotationRows)

private theorem canonicalRotation_on_numbered_row (h : c.WellFormed p)
    (row : Statement.Row (c.edgeCount * 2)) (hrow : row ∈ c.rotationRows)
    (i : Fin row.ports.length) :
    c.canonicalRotation h (c.dartNumber.symm (row.ports.get i)) =
      c.dartNumber.symm (cyclicNext row.ports i) := by
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hrow
  let position : Bridge.RowPort c.rotationRows := ⟨k, i⟩
  let equiv := (c.portNumberEquiv h).trans c.dartNumber.symm
  have heq : c.canonicalRotation h (equiv position) =
      equiv (Bridge.rotateRowPorts c.rotationRows position) := by
    simp [canonicalRotation, equiv, Bridge.transportPerm]
  change c.canonicalRotation h (c.dartNumber.symm (Bridge.edgeAt c.rotationRows position)) =
    c.dartNumber.symm (Bridge.edgeAt c.rotationRows (Bridge.rotateRowPorts c.rotationRows position))
    at heq
  rw [Bridge.edgeAt_rotateRowPorts] at heq
  exact heq

private theorem canonicalRotation_on_row (h : c.WellFormed p)
    (side : Bool) (rows : List (Row c.edgeCount))
    (hrows : ∀ row ∈ rows, c.numberedRow side row ∈ c.rotationRows)
    (row : Row c.edgeCount) (hrow : row ∈ rows) (i : Fin row.ports.length) :
    c.canonicalRotation h (row.ports.get i, side) = (cyclicNext row.ports i, side) := by
  let j : Fin (c.numberedRow side row).ports.length :=
    i.cast (by simp [numberedRow])
  simpa [numberedRow, j, Fin.cast, cyclicNext] using
    c.canonicalRotation_on_numbered_row h _ (hrows row hrow) j

private theorem cyclicNext_eq_get_finRotate {α : Type} (ports : List α) (i : Fin ports.length) :
    cyclicNext ports i = ports.get (finRotate ports.length i) := by
  unfold cyclicNext
  apply congrArg ports.get
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def]

private theorem rotate_rev_successor {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  have h := DFunLike.congr_fun (Source.Permutation.revPerm_mul_finRotate_mul_revPerm n)
    (finRotate n i)
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.symm_apply_apply] at h
  exact Fin.rev_injective (by simpa using h)

private theorem finRotate_cast {m n : ℕ} (hmn : m = n) (i : Fin m) :
    finRotate n (i.cast hmn) = (finRotate m i).cast hmn := by
  subst n
  rfl

private theorem canonicalRotation_on_boundary (h : c.WellFormed p) (i : Fin c.legs.length) :
    c.canonicalRotation h (cyclicNext c.legs i) = c.legs.get i := by
  let j : Fin c.boundaryRow.ports.length :=
    (finRotate c.legs.length i).rev.cast (by simp [boundaryRow])
  have hrow : c.boundaryRow ∈ c.rotationRows := by simp [rotationRows]
  have hr := c.canonicalRotation_on_numbered_row h c.boundaryRow hrow j
  rw [cyclicNext_eq_get_finRotate] at hr ⊢
  have input (k : Fin c.legs.length) :
      c.dartNumber.symm (c.boundaryRow.ports.get (k.rev.cast (by simp [boundaryRow]))) =
        c.legs.get k := by
    have hindex : c.legs.length - 1 - k.rev.val = k.val := by
      rw [Fin.val_rev]
      omega
    simp only [boundaryRow, List.get_eq_getElem, List.getElem_map, Equiv.symm_apply_apply,
      List.getElem_reverse]
    congr 1
  have hnext : finRotate c.boundaryRow.ports.length j = i.rev.cast (by simp [boundaryRow]) := by
    dsimp only [j]
    rw [finRotate_cast, rotate_rev_successor]
  rw [hnext, input i] at hr
  exact (congrArg (c.canonicalRotation h) (input (finRotate _ i))).symm.trans hr

/-- The canonical permutation satisfies the Challenge's orientation convention. -/
theorem canonicalRotation_matches (h : c.WellFormed p) :
    RotationMatches c (c.canonicalRotation h) := by
  refine ⟨c.canonicalRotation_on_row h false c.left ?_,
    c.canonicalRotation_on_row h true c.right ?_, c.canonicalRotation_on_boundary h⟩
  · intro row hrow
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hrow))
  · intro row hrow
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hrow))

/-- On unit incidence data, every dart's image is forced by the specified port orders. -/
theorem rotationMatches_unique (h : c.WellFormed p) (r : Equiv.Perm (Dart c))
    (hr : RotationMatches c r) : r = c.canonicalRotation h := by
  have canon := c.canonicalRotation_matches h
  apply Equiv.ext
  rintro ⟨edge, side⟩
  have cover {ports : List (Fin c.edgeCount)} {b : Bool}
      (count : ports.count edge + c.legs.count (edge, b) = 1) :
      edge ∈ ports ∨ (edge, b) ∈ c.legs := by
    by_contra! none
    rw [List.count_eq_zero_of_not_mem none.1, List.count_eq_zero_of_not_mem none.2] at count
    omega
  have boundary {b : Bool} (hm : (edge, b) ∈ c.legs) :
      r (edge, b) = c.canonicalRotation h (edge, b) := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    let j := (finRotate c.legs.length).symm i
    have hj : cyclicNext c.legs j = (edge, b) := by
      rw [cyclicNext_eq_get_finRotate, show finRotate c.legs.length j = i from
        (finRotate c.legs.length).apply_symm_apply i, hi]
    simpa only [hj] using (hr.2.2 j).trans (canon.2.2 j).symm
  cases side
  · rcases cover (h.2.2 edge).1 with inside | outside
    · obtain ⟨row, hrow, he⟩ := List.mem_flatMap.mp inside
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact (hr.1 row hrow i).trans (canon.1 row hrow i).symm
    · exact boundary outside
  · rcases cover (h.2.2 edge).2.1 with inside | outside
    · obtain ⟨row, hrow, he⟩ := List.mem_flatMap.mp inside
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact (hr.2.1 row hrow i).trans (canon.2.1 row hrow i).symm
    · exact boundary outside

/-- Close the boundary at one vertex to obtain the core finite map. -/
def toMapCode (h : c.WellFormed p) : MapCode :=
  Bridge.toMapCode c.toHolant (c.canonicalRotation h)

theorem toMapCode_wellFormed (h : c.WellFormed p) : (c.toMapCode h).WellFormed :=
  Bridge.toMapCode_wellFormed _ _

@[simp] theorem toMapCode_edgeCount (h : c.WellFormed p) :
    (c.toMapCode h).edgeCount = c.edgeCount :=
  Bridge.toMapCode_edgeCount _ _

theorem toMapCode_rotation (h : c.WellFormed p) (dart : Dart c) :
    (c.toMapCode h).rotation (c.dartNumber dart) = c.dartNumber (c.canonicalRotation h dart) :=
  Bridge.toMapCode_rotation_dart _ _ _

theorem toMapCode_pairing (h : c.WellFormed p) (dart : Dart c) :
    (c.toMapCode h).pairing (c.dartNumber dart) = c.dartNumber (flipPerm c dart) :=
  Bridge.toMapCode_pairing_dart _ _ _

theorem toMapCode_vertexCount (h : c.WellFormed p) :
    (c.toMapCode h).vertexCount = c.vertexCount := by
  let rotation := Bridge.rotateRowPorts c.rotationRows
  let numbers := c.portNumberEquiv h
  have hrotate : (c.toMapCode h).rotation = Bridge.transportPerm numbers rotation := by
    funext dart
    change Bridge.transportPerm c.dartNumber (c.canonicalRotation h) dart =
      Bridge.transportPerm numbers rotation dart
    simp [canonicalRotation, numbers, rotation, Bridge.transportPerm, Function.comp_def]
  calc
    (c.toMapCode h).vertexCount =
        Source.Permutation.orbitCount (Bridge.transportPerm numbers rotation) := by
      unfold MapCode.vertexCount
      exact Source.Permutation.countOrbits_eq_orbitCount _ _ (congrFun hrotate.symm)
    _ = Source.Permutation.orbitCount rotation := by
      symm
      apply Source.Permutation.orbitCount_conj_equiv numbers
      intro dart
      simp [Bridge.transportPerm]
    _ = c.vertexCount := by
      rw [show rotation = Bridge.rotateRowPorts c.rotationRows from rfl,
        Bridge.orbitCount_rotateRowPorts]
      cases he : c.legs <;> simp [rotationRows, vertexCount, List.filter_map, Function.comp_def,
        numberedRow, boundaryRow, he, Nat.add_assoc]

theorem toMapCode_faceCount (h : c.WellFormed p) :
    (c.toMapCode h).faceCount = orbitCount {(flipPerm c).trans (c.canonicalRotation h)} := by
  calc
    (c.toMapCode h).faceCount =
        Statement.orbitCount c.toHolant (Statement.facePerm c.toHolant (c.canonicalRotation h)) :=
      Bridge.toMapCode_faceCount c.toHolant (c.canonicalRotation h)
    _ = orbitCount {(Statement.flipPerm c.toHolant).trans (c.canonicalRotation h)} :=
      holant_orbitCount_eq c.toHolant _
    _ = _ := congrArg
      (fun flip : Equiv.Perm (Dart c) => orbitCount {flip.trans (c.canonicalRotation h)})
      c.flipPerm_toHolant

theorem toMapCode_componentCount (h : c.WellFormed p) :
    (c.toMapCode h).componentCount = orbitCount {c.canonicalRotation h, flipPerm c} := by
  calc
    (c.toMapCode h).componentCount = Statement.componentCount c.toHolant (c.canonicalRotation h) :=
      Bridge.toMapCode_componentCount c.toHolant (c.canonicalRotation h)
    _ = orbitCount {c.canonicalRotation h, Statement.flipPerm c.toHolant} :=
      holant_componentCount_eq c.toHolant _
    _ = _ := congrArg
      (fun flip : Equiv.Perm (Dart c) => orbitCount {c.canonicalRotation h, flip})
      c.flipPerm_toHolant

/-- For well-formed codes the executable finite map tests exactly Challenge planarity. -/
theorem isPlane_iff_toMapCode (h : c.WellFormed p) : c.IsPlane ↔ (c.toMapCode h).IsPlanar := by
  constructor
  · rintro ⟨r, hr, euler⟩
    rw [c.rotationMatches_unique h r hr] at euler
    refine ⟨c.toMapCode_wellFormed h, ?_⟩
    rw [MapCode.eulerCharacteristic, c.toMapCode_vertexCount h, c.toMapCode_edgeCount h,
      c.toMapCode_faceCount h, c.toMapCode_componentCount h]
    omega
  · rintro ⟨_, euler⟩
    rw [MapCode.eulerCharacteristic, c.toMapCode_vertexCount h, c.toMapCode_edgeCount h,
      c.toMapCode_faceCount h, c.toMapCode_componentCount h, Nat.cast_zero, mul_zero,
      sub_zero] at euler
    exact ⟨c.canonicalRotation h, c.canonicalRotation_matches h, by omega⟩

/-- Decide planarity by finite orbit and component counts for the canonical rotation. -/
def decidableIsPlane (h : c.WellFormed p) : Decidable c.IsPlane :=
  decidable_of_iff (c.toMapCode h).IsPlanar (c.isPlane_iff_toMapCode h).symm

end Code

end Undec
