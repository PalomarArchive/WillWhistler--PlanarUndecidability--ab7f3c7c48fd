module

public import Undec.Core.Holant.Statement.EncodingSize

/-!
# Disjoint union of concrete bipartite inputs

The two inputs retain their row and port order. Their edge sets occupy the
initial and final segments of the combined finite edge set.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Rename every edge in a row, preserving its signature label and port order. -/
def Row.mapEdges {e f : ℕ} (rename : Fin e → Fin f) (row : Row e) : Row f where
  label := row.label
  ports := row.ports.map rename

@[simp] theorem Row.mapEdges_ports_length {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e) :
    (row.mapEdges rename).ports.length = row.ports.length := by
  simp [Row.mapEdges]

theorem Row.get_mapEdges {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e)
    (i : Fin (row.mapEdges rename).ports.length) :
    (row.mapEdges rename).ports.get i =
      rename (row.ports.get
        (Fin.cast (Row.mapEdges_ports_length rename row) i)) := by
  rcases row with ⟨label, ports⟩
  rcases i with ⟨index, hi⟩
  simp [Row.mapEdges, List.get_eq_getElem]
  rfl

/-- The next-port operation commutes with edge renaming. -/
theorem Row.nextPort_mapEdges {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e)
    (i : Fin (row.mapEdges rename).ports.length) :
    (row.mapEdges rename).nextPort i =
      rename (row.nextPort (Fin.cast (Row.mapEdges_ports_length rename row) i)) := by
  simp [Row.nextPort, Row.mapEdges]
  rfl

/-- Put two bipartite codes side by side, with disjoint edge names. -/
def RawCode.disjointUnion (first second : RawCode) : RawCode where
  edgeCount := first.edgeCount + second.edgeCount
  left :=
    first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount))
  right :=
    first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount))

@[simp] theorem RawCode.disjointUnion_edgeCount (first second : RawCode) :
    (first.disjointUnion second).edgeCount =
      first.edgeCount + second.edgeCount := rfl

@[simp] theorem RawCode.disjointUnion_left (first second : RawCode) :
    (first.disjointUnion second).left =
      first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)) := rfl

@[simp] theorem RawCode.disjointUnion_right (first second : RawCode) :
    (first.disjointUnion second).right =
      first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)) := rfl

/-- Edge renaming leaves label validity and arity unchanged. -/
theorem Row.valid_mapEdges {K : Type} {d e f : ℕ}
    (side : List (Signature K d)) (rename : Fin e → Fin f)
    (row : Row e) :
    (row.mapEdges rename).Valid side ↔ row.Valid side := by
  simp [Row.Valid, Row.mapEdges]

/-- Flattening all rows commutes with renaming their edges. -/
theorem sidePorts_mapEdges {e f : ℕ}
    (rows : List (Row e)) (rename : Fin e → Fin f) :
    sidePorts (rows.map (Row.mapEdges rename)) =
      (sidePorts rows).map rename := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simpa [sidePorts, Row.mapEdges] using
        congrArg (row.ports.map rename ++ ·) ih

@[simp] theorem sidePorts_append {e : ℕ}
    (first second : List (Row e)) :
    sidePorts (first ++ second) = sidePorts first ++ sidePorts second := by
  simp [sidePorts]

private theorem castAdd_ne_natAdd {m n : ℕ}
    (first : Fin m) (second : Fin n) :
    Fin.castAdd n first ≠ Fin.natAdd m second := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private theorem count_union_left {m n : ℕ}
    (first : List (Fin m)) (second : List (Fin n))
    (edge : Fin m) :
    (first.map (Fin.castAdd n) ++ second.map (Fin.natAdd m)).count
        (Fin.castAdd n edge) = first.count edge := by
  rw [List.count_append,
    List.count_map_of_injective first (Fin.castAdd n)
      (Fin.castAdd_injective m n) edge]
  have hnone : Fin.castAdd n edge ∉ second.map (Fin.natAdd m) := by
    intro hmem
    obtain ⟨other, _, heq⟩ := List.mem_map.mp hmem
    exact (castAdd_ne_natAdd edge other) heq.symm
  rw [List.count_eq_zero_of_not_mem hnone, Nat.add_zero]

private theorem count_union_right {m n : ℕ}
    (first : List (Fin m)) (second : List (Fin n))
    (edge : Fin n) :
    (first.map (Fin.castAdd n) ++ second.map (Fin.natAdd m)).count
        (Fin.natAdd m edge) = second.count edge := by
  rw [List.count_append,
    List.count_map_of_injective second (Fin.natAdd m)
      (Fin.natAdd_injective n m) edge]
  have hnone : Fin.natAdd m edge ∉ first.map (Fin.castAdd n) := by
    intro hmem
    obtain ⟨other, _, heq⟩ := List.mem_map.mp hmem
    exact (castAdd_ne_natAdd other edge) heq
  rw [List.count_eq_zero_of_not_mem hnone, Nat.zero_add]

/-- The union has one port for each of its edges on either fixed side. -/
theorem RawCode.disjointUnion_side_count
    (first second : RawCode)
    (firstRows : List (Row first.edgeCount))
    (secondRows : List (Row second.edgeCount))
    (hfirst : ∀ edge : Fin first.edgeCount,
      (sidePorts firstRows).count edge = 1)
    (hsecond : ∀ edge : Fin second.edgeCount,
      (sidePorts secondRows).count edge = 1) :
    ∀ edge : Fin (first.edgeCount + second.edgeCount),
      (sidePorts
        (firstRows.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
          secondRows.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).count edge = 1 := by
  intro edge
  rw [sidePorts_append, sidePorts_mapEdges, sidePorts_mapEdges]
  induction edge using Fin.addCases with
  | left edge => exact (count_union_left _ _ edge).trans (hfirst edge)
  | right edge => exact (count_union_right _ _ edge).trans (hsecond edge)

/-- Every row of a valid disjoint union retains a valid signature label. -/
theorem RawCode.disjointUnion_rows_valid {K : Type} {d : ℕ}
    (palette : Palette K d) (first second : RawCode)
    (hfirst : first.WellFormed palette)
    (hsecond : second.WellFormed palette) :
    (∀ row ∈ (first.disjointUnion second).left, row.Valid palette.left) ∧
      (∀ row ∈ (first.disjointUnion second).right,
        row.Valid palette.right) := by
  constructor
  · intro row hrow
    change row ∈ first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hfirst.1 old hmem)
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hsecond.1 old hmem)
  · intro row hrow
    change row ∈ first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hfirst.2.1 old hmem)
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hsecond.2.1 old hmem)

/-- Disjoint union preserves palette validity, including one-use edge
incidence on each side. -/
theorem RawCode.disjointUnion_wellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (first second : RawCode)
    (hfirst : first.WellFormed palette)
    (hsecond : second.WellFormed palette) :
    (first.disjointUnion second).WellFormed palette := by
  obtain ⟨hleft, hright⟩ :=
    RawCode.disjointUnion_rows_valid palette first second hfirst hsecond
  refine ⟨hleft, hright, ?_, ?_⟩
  · exact RawCode.disjointUnion_side_count first second first.left second.left
      hfirst.2.2.1 hsecond.2.2.1
  · exact RawCode.disjointUnion_side_count first second first.right second.right
      hfirst.2.2.2 hsecond.2.2.2

/-- A union has the active vertices of both components. -/
theorem activeRows_mapEdges {e f : ℕ}
    (rows : List (Row e)) (rename : Fin e → Fin f) :
    ((rows.map (Row.mapEdges rename)).filter
      (fun row => !row.ports.isEmpty)).length =
      (rows.filter (fun row => !row.ports.isEmpty)).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      cases hports : row.ports with
      | nil => simpa [Row.mapEdges, hports] using ih
      | cons edge ports => simpa [Row.mapEdges, hports] using congrArg Nat.succ ih

theorem RawCode.activeVertexCount_disjointUnion
    (first second : RawCode) :
    activeVertexCount (first.disjointUnion second) =
      activeVertexCount first + activeVertexCount second := by
  simp only [activeVertexCount, RawCode.disjointUnion,
    List.filter_append, List.length_append]
  rw [activeRows_mapEdges, activeRows_mapEdges,
    activeRows_mapEdges, activeRows_mapEdges]
  omega

/-- Renaming edges is equivalent to precomposing the assignment. -/
theorem rowValue_mapEdges {K : Type} [Zero K] {d e f : ℕ}
    (side : List (Signature K d)) (rename : Fin e → Fin f)
    (assignment : Fin f → Fin d) (row : Row e) :
    rowValue side assignment (row.mapEdges rename) =
      rowValue side (assignment ∘ rename) row := by
  simp [rowValue, Row.mapEdges]

private theorem rowValues_prod_mapEdges {K : Type} [CommMonoidWithZero K]
    {d e f : ℕ} (side : List (Signature K d))
    (rename : Fin e → Fin f) (assignment : Fin f → Fin d)
    (rows : List (Row e)) :
    ((rows.map (Row.mapEdges rename)).map
      (rowValue side assignment)).prod =
      (rows.map (rowValue side (assignment ∘ rename))).prod := by
  congr 1
  simp [List.map_map, rowValue_mapEdges, Function.comp_def]

/-- Edge assignments on a union split into assignments on its two inputs. -/
def splitAssignments (first second d : ℕ) :
    (Fin (first + second) → Fin d) ≃
      (Fin first → Fin d) × (Fin second → Fin d) :=
  (Equiv.arrowCongr
    (finSumFinEquiv (m := first) (n := second)).symm
    (Equiv.refl (Fin d))).trans
      (Equiv.sumArrowEquivProdArrow (Fin first) (Fin second) (Fin d))

@[simp] theorem splitAssignments_fst (first second d : ℕ)
    (assignment : Fin (first + second) → Fin d) :
    (splitAssignments first second d assignment).1 =
      assignment ∘ Fin.castAdd second := by
  rfl

@[simp] theorem splitAssignments_snd (first second d : ℕ)
    (assignment : Fin (first + second) → Fin d) :
    (splitAssignments first second d assignment).2 =
      assignment ∘ Fin.natAdd first := by
  rfl

private theorem union_assignment_weight {K : Type} [CommSemiring K]
    {d : ℕ} (palette : Palette K d) (first second : RawCode)
    (assignment : Fin (first.edgeCount + second.edgeCount) → Fin d) :
    ((first.disjointUnion second).left.map
        (rowValue palette.left assignment)).prod *
      ((first.disjointUnion second).right.map
        (rowValue palette.right assignment)).prod =
      ((first.left.map (rowValue palette.left
          (assignment ∘ Fin.castAdd second.edgeCount))).prod *
        (first.right.map (rowValue palette.right
          (assignment ∘ Fin.castAdd second.edgeCount))).prod) *
      ((second.left.map (rowValue palette.left
          (assignment ∘ Fin.natAdd first.edgeCount))).prod *
        (second.right.map (rowValue palette.right
          (assignment ∘ Fin.natAdd first.edgeCount))).prod) := by
  simp only [RawCode.disjointUnion_left, RawCode.disjointUnion_right,
    List.map_append, List.prod_append, rowValues_prod_mapEdges]
  ac_rfl

/-- The exact Holant value is multiplicative on disjoint bipartite codes.
This holds even before imposing validity or planarity. -/
theorem holant_disjointUnion {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (first second : RawCode) :
    holant palette (first.disjointUnion second) =
      holant palette first * holant palette second := by
  classical
  let firstTerm : (Fin first.edgeCount → Fin d) → K :=
    fun assignment =>
      (first.left.map (rowValue palette.left assignment)).prod *
      (first.right.map (rowValue palette.right assignment)).prod
  let secondTerm : (Fin second.edgeCount → Fin d) → K :=
    fun assignment =>
      (second.left.map (rowValue palette.left assignment)).prod *
      (second.right.map (rowValue palette.right assignment)).prod
  calc
    holant palette (first.disjointUnion second) =
        ∑ assignment : Fin (first.edgeCount + second.edgeCount) → Fin d,
          firstTerm (assignment ∘ Fin.castAdd second.edgeCount) *
            secondTerm (assignment ∘ Fin.natAdd first.edgeCount) := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      exact union_assignment_weight palette first second assignment
    _ = ∑ pair : (Fin first.edgeCount → Fin d) ×
          (Fin second.edgeCount → Fin d),
          firstTerm pair.1 * secondTerm pair.2 := by
      apply Fintype.sum_equiv
        (splitAssignments first.edgeCount second.edgeCount d)
      intro assignment
      simp
    _ = holant palette first * holant palette second := by
      simp only [Fintype.sum_prod_type, ← Fintype.sum_mul_sum]
      rfl

private theorem encodeList_append_length_le {α : Type}
    (encode : α → List Alphabet) (first second : List α) :
    (encodeList encode (first ++ second)).length ≤
      (encodeList encode first).length +
        (encodeList encode second).length := by
  rw [encodeList_length, encodeList_length, encodeList_length]
  simp [List.map_append, List.sum_append]
  omega

private theorem encodePorts_mapEdges_length_le {e f : ℕ}
    (ports : List (Fin e)) (rename : Fin e → Fin f) (bound : ℕ)
    (hbound : ∀ edge, (encodeNat (rename edge).val).length ≤ bound) :
    (encodeList (fun edge : Fin f => encodeNat edge.val)
      (ports.map rename)).length ≤
      (encodeList (fun edge : Fin e => encodeNat edge.val) ports).length +
        bound * ports.length := by
  induction ports with
  | nil => simp [encodeList_length]
  | cons edge ports ih =>
      rw [List.map_cons, encodeList_length_cons,
        encodeList_length_cons, List.length_cons]
      have h := hbound edge
      simpa only [Nat.mul_add, Nat.mul_one] using
        (show
          1 + (encodeNat (rename edge).val).length +
              (encodeList (fun edge : Fin f => encodeNat edge.val)
                (ports.map rename)).length ≤
            1 + (encodeNat edge.val).length +
              (encodeList (fun edge : Fin e => encodeNat edge.val)
                ports).length +
              (bound * ports.length + bound) by omega)

private theorem encodeRow_mapEdges_length_le {e f : ℕ}
    (row : Row e) (rename : Fin e → Fin f) (bound : ℕ)
    (hbound : ∀ edge, (encodeNat (rename edge).val).length ≤ bound) :
    (encodeRow (row.mapEdges rename)).length ≤
      (encodeRow row).length + bound * row.ports.length := by
  rw [encodeRow_length, encodeRow_length]
  have hports := encodePorts_mapEdges_length_le row.ports rename bound hbound
  simp only [Row.mapEdges] at hports ⊢
  omega

theorem encodeRows_mapEdges_length_le {e f : ℕ}
    (rows : List (Row e)) (rename : Fin e → Fin f) (bound : ℕ)
    (hbound : ∀ edge, (encodeNat (rename edge).val).length ≤ bound) :
    (encodeList encodeRow (rows.map (Row.mapEdges rename))).length ≤
      (encodeList encodeRow rows).length +
        bound * (sidePorts rows).length := by
  induction rows with
  | nil => simp [encodeList_length, sidePorts]
  | cons row rows ih =>
      rw [List.map_cons, encodeList_length_cons,
        encodeList_length_cons]
      have hrow := encodeRow_mapEdges_length_le row rename bound hbound
      have hports : (sidePorts (row :: rows)).length =
          row.ports.length + (sidePorts rows).length := by
        simp [sidePorts]
      rw [hports, Nat.mul_add]
      omega

/-- Renaming an edge inside a union gives an index below the total edge
count, so its binary code has a uniform linear length bound. -/
private theorem encodeUnionEdge_bound {m n : ℕ}
    (edge : Fin (m + n)) :
    (encodeNat edge.val).length ≤ m + n + 1 := by
  have h := encodeNat_length_le_self_add_one edge.val
  omega

/-- Explicit bit-length bound for the concrete union constructor. The
number of written port entries is visible in the original codes. -/
theorem encodeRawCode_disjointUnion_length_le
    (first second : RawCode) :
    (encodeRawCode (first.disjointUnion second)).length ≤
      (encodeRawCode first).length + (encodeRawCode second).length +
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.left).length +
            (sidePorts first.right).length +
            (sidePorts second.left).length +
            (sidePorts second.right).length) +
        (first.edgeCount + second.edgeCount + 1) := by
  let bound := first.edgeCount + second.edgeCount + 1
  have hleft :
      (encodeList encodeRow (first.disjointUnion second).left).length ≤
        (encodeList encodeRow first.left).length +
          (encodeList encodeRow second.left).length +
          bound * ((sidePorts first.left).length +
            (sidePorts second.left).length) := by
    change (encodeList encodeRow
      (first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).length ≤ _
    have hfirst := encodeRows_mapEdges_length_le first.left
      (Fin.castAdd second.edgeCount) bound
      (fun edge => encodeUnionEdge_bound
        (Fin.castAdd second.edgeCount edge))
    have hsecond := encodeRows_mapEdges_length_le second.left
      (Fin.natAdd first.edgeCount) bound
      (fun edge => encodeUnionEdge_bound
        (Fin.natAdd first.edgeCount edge))
    have happend := encodeList_append_length_le encodeRow
      (first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)))
      (second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)))
    dsimp only [bound] at hfirst hsecond ⊢
    rw [Nat.mul_add]
    omega
  have hright :
      (encodeList encodeRow (first.disjointUnion second).right).length ≤
        (encodeList encodeRow first.right).length +
          (encodeList encodeRow second.right).length +
          bound * ((sidePorts first.right).length +
            (sidePorts second.right).length) := by
    change (encodeList encodeRow
      (first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).length ≤ _
    have hfirst := encodeRows_mapEdges_length_le first.right
      (Fin.castAdd second.edgeCount) bound
      (fun edge => encodeUnionEdge_bound
        (Fin.castAdd second.edgeCount edge))
    have hsecond := encodeRows_mapEdges_length_le second.right
      (Fin.natAdd first.edgeCount) bound
      (fun edge => encodeUnionEdge_bound
        (Fin.natAdd first.edgeCount edge))
    have happend := encodeList_append_length_le encodeRow
      (first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)))
      (second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)))
    dsimp only [bound] at hfirst hsecond ⊢
    rw [Nat.mul_add]
    omega
  have hnat := encodeNat_length_le_self_add_one
    (first.edgeCount + second.edgeCount)
  rw [encodeRawCode_length, encodeRawCode_length,
    encodeRawCode_length]
  simp only [RawCode.disjointUnion_edgeCount]
  dsimp only [bound] at hleft hright
  have hmul :
      (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.left).length +
            (sidePorts first.right).length +
            (sidePorts second.left).length +
            (sidePorts second.right).length) =
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.left).length +
            (sidePorts second.left).length) +
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.right).length +
            (sidePorts second.right).length) := by
    ring
  rw [hmul]
  simp only [RawCode.disjointUnion_left,
    RawCode.disjointUnion_right] at hleft hright ⊢
  let leftSize := (encodeList encodeRow
      (first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).length
  let rightSize := (encodeList encodeRow
      (first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).length
  have hleft' : leftSize ≤
      (encodeList encodeRow first.left).length +
        (encodeList encodeRow second.left).length +
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.left).length +
            (sidePorts second.left).length) := hleft
  have hright' : rightSize ≤
      (encodeList encodeRow first.right).length +
        (encodeList encodeRow second.right).length +
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.right).length +
            (sidePorts second.right).length) := hright
  clear hleft hright
  change 4 + (encodeNat (first.edgeCount + second.edgeCount)).length +
      leftSize + rightSize ≤
    4 + (encodeNat first.edgeCount).length +
      (encodeList encodeRow first.left).length +
      (encodeList encodeRow first.right).length +
      (4 + (encodeNat second.edgeCount).length +
        (encodeList encodeRow second.left).length +
        (encodeList encodeRow second.right).length) +
      ((first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.left).length +
            (sidePorts second.left).length) +
        (first.edgeCount + second.edgeCount + 1) *
          ((sidePorts first.right).length +
            (sidePorts second.right).length)) +
      (first.edgeCount + second.edgeCount + 1)
  omega

/-- On palette-valid inputs, the serialized union has an explicit quadratic
bit-length bound in the sum of its two serialized input lengths. -/
theorem encodeRawCode_disjointUnion_length_le_quadratic
    {K : Type} {d : ℕ} (palette : Palette K d)
    (first second : RawCode)
    (hfirst : first.WellFormed palette)
    (hsecond : second.WellFormed palette) :
    (encodeRawCode (first.disjointUnion second)).length ≤
      2 * ((encodeRawCode first).length +
        (encodeRawCode second).length + 1) ^ 2 := by
  let inputLength :=
    (encodeRawCode first).length + (encodeRawCode second).length
  let edgeCount := first.edgeCount + second.edgeCount
  have hedges : edgeCount ≤ inputLength := by
    have h₁ := edgeCount_le_encodeRawCode_length palette first hfirst
    have h₂ := edgeCount_le_encodeRawCode_length palette second hsecond
    dsimp only [edgeCount, inputLength]
    omega
  have hports :
      (sidePorts first.left).length +
        (sidePorts first.right).length +
        (sidePorts second.left).length +
        (sidePorts second.right).length = 2 * edgeCount := by
    rw [sidePorts_length_of_count_one first.left hfirst.2.2.1,
      sidePorts_length_of_count_one first.right hfirst.2.2.2,
      sidePorts_length_of_count_one second.left hsecond.2.2.1,
      sidePorts_length_of_count_one second.right hsecond.2.2.2]
    dsimp only [edgeCount]
    omega
  have hraw := encodeRawCode_disjointUnion_length_le first second
  rw [hports] at hraw
  change (encodeRawCode (first.disjointUnion second)).length ≤
    2 * (inputLength + 1) ^ 2
  have hmul : (edgeCount + 1) * (2 * edgeCount) ≤
      (inputLength + 1) * (2 * inputLength) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only [inputLength, edgeCount] at hedges hmul hraw ⊢
  nlinarith

end Undec.Core.Holant.Statement
