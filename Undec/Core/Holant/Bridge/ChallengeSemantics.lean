module

public import Undec.Core.Holant.Statement.Defs
public import Undec.Core.Holant.Problem.BipartiteHolantEncoding

/-!
# The statement's finite Holant syntax in the integrated foundation

This module imports the canonical definitions from
`Undec.Core.Holant.Statement.Defs`. It never imports the self-contained
`Challenge` module or its admitted theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Holant
open Undec.Core.Holant.Statement

/-- A challenge signature list, indexed by its canonical list positions. -/
def languageOfList {K : Type} {d : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) :
    WeightedLanguage K d where
  signatureCount := side.length
  arity label := (side.get label).arity
  signature label := (side.get label).table

@[simp]
theorem languageOfList_signatureCount {K : Type} {d : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) :
    (languageOfList side).signatureCount = side.length := rfl

@[simp]
theorem languageOfList_arity {K : Type} {d : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (label : Fin side.length) :
    (languageOfList side).arity label = (side.get label).arity := rfl

@[simp]
theorem languageOfList_signature {K : Type} {d : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (label : Fin side.length) :
    (languageOfList side).signature label = (side.get label).table := rfl

/-- Forget the `Fin` edge bounds after serialising one challenge row. -/
def rawConstraintOfRow {e : ℕ} (row : Undec.Core.Holant.Statement.Row e) :
    CSP.RawConstraint where
  label := row.label
  scope := row.ports.map Fin.val

/-- The raw instance obtained by forgetting the bounds already present in
the challenge's `Fin` ports. Row and port order are preserved literally. -/
def rawCodeOfCode (code : Undec.Core.Holant.Statement.RawCode) :
    RawBipartiteInstance where
  edgeCount := code.edgeCount
  leftConstraints := code.left.map rawConstraintOfRow
  rightConstraints := code.right.map rawConstraintOfRow

@[simp]
theorem rawCodeOfCode_edgeCount (code : Undec.Core.Holant.Statement.RawCode) :
    (rawCodeOfCode code).edgeCount = code.edgeCount := rfl

@[simp]
theorem rawConstraintOfRow_label {e : ℕ}
    (row : Undec.Core.Holant.Statement.Row e) :
    (rawConstraintOfRow row).label = row.label := rfl

@[simp]
theorem rawConstraintOfRow_scope {e : ℕ}
    (row : Undec.Core.Holant.Statement.Row e) :
    (rawConstraintOfRow row).scope = row.ports.map Fin.val := rfl

/-- A row satisfying the challenge's label and arity checks satisfies the
foundation's label, arity and variable-bound checks. -/
theorem rawConstraintOfRow_wellFormed
    {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (row : Undec.Core.Holant.Statement.Row e)
    (hrow : row.Valid side) :
    (rawConstraintOfRow row).WellFormed
      (languageOfList side).toIndexedArityFamily e := by
  obtain ⟨hlabel, harity⟩ := hrow
  refine ⟨hlabel, ?_, ?_⟩
  · simpa [rawConstraintOfRow, languageOfList] using harity
  · intro value hmem
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hmem
    exact edge.isLt

/-- On a row whose ports are already bounded by `Fin`, the foundation's
local checks recover exactly the challenge's label and arity checks. -/
theorem row_valid_of_rawConstraint_wellFormed
    {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (row : Undec.Core.Holant.Statement.Row e)
    (hrow : (rawConstraintOfRow row).WellFormed
      (languageOfList side).toIndexedArityFamily e) :
    row.Valid side := by
  refine ⟨hrow.label_lt, ?_⟩
  simpa [rawConstraintOfRow, languageOfList] using hrow.scopeLength

/-- The row check is identical in both code models. -/
theorem row_valid_iff_rawConstraint_wellFormed
    {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (row : Undec.Core.Holant.Statement.Row e) :
    row.Valid side ↔
      (rawConstraintOfRow row).WellFormed
        (languageOfList side).toIndexedArityFamily e := by
  constructor
  · exact rawConstraintOfRow_wellFormed side row
  · exact row_valid_of_rawConstraint_wellFormed side row

/-- The challenge's row validation implies the foundation's two local CSP
validation conditions. The edge-incidence condition is treated separately. -/
theorem rawCodeOfCode_sideWellFormed
    {K : Type} {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode)
    (hwell : code.WellFormed palette) :
    (rawCodeOfCode code).leftCode.WellFormed
        (languageOfList palette.left).toIndexedArityFamily ∧
      (rawCodeOfCode code).rightCode.WellFormed
        (languageOfList palette.right).toIndexedArityFamily := by
  constructor
  · constructor
    intro item hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    exact rawConstraintOfRow_wellFormed palette.left row (hwell.1 row hrow)
  · constructor
    intro item hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    exact rawConstraintOfRow_wellFormed palette.right row (hwell.2.1 row hrow)

/-- A checked foundation side recovers validity of each challenge row. -/
theorem rows_valid_of_rawSide_wellFormed
    {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily) :
    ∀ row ∈ rows, row.Valid side := by
  intro row hrow
  apply row_valid_of_rawConstraint_wellFormed side row
  exact hlocal.constraintWellFormed
    (rawConstraintOfRow row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)

/-- Counting ports through the finite index of one row is the same as
counting the corresponding edge in that row's ordered list. -/
theorem card_ports_eq_count {e : ℕ}
    (ports : List (Fin e)) (edge : Fin e) :
    Fintype.card {i : Fin ports.length // ports.get i = edge} =
      ports.count edge := by
  classical
  rw [Fintype.card_subtype]
  let v : List.Vector (Fin e) ports.length := ⟨ports, rfl⟩
  have hv (i : Fin ports.length) : v.get i = ports.get i := by rfl
  have h := Fin.card_filter_univ_eq_vector_get_eq_count edge v
  simpa only [hv, v, List.Vector.toList_mk] using h

/-- The foundation's incidence degree for an ordered row table is exactly
the number of times the edge appears in the flattened challenge port list. -/
theorem incidenceDegree_rows {e : ℕ}
    (rows : List (Undec.Core.Holant.Statement.Row e)) (edge : Fin e) :
    EdgeCSP.incidenceDegree
      (fun i : Fin rows.length => (rows.get i).ports.length)
      (fun i j => (rows.get i).ports.get j) edge =
        (Undec.Core.Holant.Statement.sidePorts rows).count edge := by
  unfold EdgeCSP.incidenceDegree Undec.Core.Holant.Statement.sidePorts
  simp_rw [card_ports_eq_count]
  rw [← Fin.sum_ofFn]
  have hmap :
      (List.ofFn fun x : Fin rows.length =>
        List.count edge (rows.get x).ports) =
        rows.map (fun row => row.ports.count edge) := by
    calc
      _ = (List.ofFn rows.get).map (fun row => row.ports.count edge) := by
        rw [List.map_ofFn]
        rfl
      _ = _ := by rw [List.ofFn_get]
  rw [hmap, List.count_flatMap]
  rfl

private theorem constraintAt_rows {e : ℕ} (rows : List (Row e))
    (i : Fin rows.length) :
    (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).constraintAt
      (Fin.cast (by simp) i) = rawConstraintOfRow (rows.get i) := by
  apply CSP.RawConstraint.ext
  · simp [CSP.RawInstance.constraintAt, Encoding.Table.entry, rawConstraintOfRow]
  · simp [CSP.RawInstance.constraintAt, Encoding.Table.entry, rawConstraintOfRow]

private theorem labelAt_rows {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (i : Fin rows.length) :
    ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
      (Fin.cast (by simp) i)).val = (rows.get i).label := by
  simp [CSP.RawInstance.labelAt, constraintAt_rows]

private theorem arity_rows {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (i : Fin rows.length) :
    (languageOfList side).arity
      ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
      (Fin.cast (by simp) i)) = (rows.get i).ports.length := by
  have h := ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).constraintAtWellFormed
    hlocal (Fin.cast (by simp) i)).scopeLength
  simp only [constraintAt_rows, rawConstraintOfRow_scope, List.length_map] at h
  simpa only [CSP.RawInstance.labelAt, constraintAt_rows] using h.symm

private theorem variableAt_rows {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (i : Fin rows.length)
    (j : Fin ((languageOfList side).arity
      ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
        (Fin.cast (by simp) i)))) :
    (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt hlocal
      (Fin.cast (by simp) i) j =
      (rows.get i).ports.get (Fin.cast (arity_rows side rows hlocal i) j) := by
  apply Fin.ext
  simp [CSP.RawInstance.variableAt, Encoding.Table.boundedEntry,
    Encoding.Table.entry, constraintAt_rows, rawConstraintOfRow]

private theorem incidenceDegree_congr {α E : Type} [Fintype α] [DecidableEq E]
    {a b : α → ℕ} {v : ∀ i, Fin (a i) → E}
    {w : ∀ i, Fin (b i) → E}
    (hA : a = b)
    (hV : ∀ i (j : Fin (a i)), v i j = w i (Fin.cast (congrFun hA i) j))
    (edge : E) :
    EdgeCSP.incidenceDegree a v edge = EdgeCSP.incidenceDegree b w edge := by
  cases hA
  have h : v = w := by
    funext i j
    simpa only [Fin.cast_eq_self] using hV i j
  rw [h]


private theorem incidenceDegree_fin_cast {E : Type} [DecidableEq E]
    {n m : ℕ} (h : n = m) (a : Fin m → ℕ)
    (v : ∀ i : Fin m, Fin (a i) → E) (edge : E) :
    EdgeCSP.incidenceDegree (fun i : Fin n => a (Fin.cast h i))
      (fun i j => v (Fin.cast h i) j) edge =
    EdgeCSP.incidenceDegree a v edge := by
  cases h
  rfl

/-- The foundation's checked incidence degree equals the challenge's
flattened port count at every edge, with no unit-incidence assumption. -/
theorem sideIncidenceDegree_rows {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (edge : Fin e) :
    EdgeCSP.incidenceDegree
      (fun index : Fin (rows.map rawConstraintOfRow).length =>
        (languageOfList side).arity
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal index))
      (fun index => (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
        hlocal index) edge =
      (sidePorts rows).count edge := by
  simp only at *
  have hA :
      (fun i : Fin rows.length =>
        (languageOfList side).arity
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt
            hlocal (Fin.cast (by simp) i))) =
      (fun i : Fin rows.length => (rows.get i).ports.length) := by
    funext i
    exact arity_rows side rows hlocal i
  have hEq : EdgeCSP.incidenceDegree
    (fun i : Fin rows.length =>
      (languageOfList side).arity
        ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
          (Fin.cast (by simp) i)))
    (fun i j => (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
      hlocal (Fin.cast (by simp) i) j) edge =
    EdgeCSP.incidenceDegree
      (fun i : Fin rows.length => (rows.get i).ports.length)
      (fun i j => (rows.get i).ports.get j) edge := by
    apply incidenceDegree_congr hA
    intro i j
    exact variableAt_rows side rows hlocal i j
  have hcast := incidenceDegree_fin_cast
    (by simp : rows.length = (rows.map rawConstraintOfRow).length)
    (fun index => (languageOfList side).arity
      ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal index))
    (fun index => (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
      hlocal index) edge
  exact hcast.symm.trans
    (hEq.trans (incidenceDegree_rows rows edge))

/-- Unit incidence has the same meaning in either representation. -/
theorem sideIncidence_rows_iff {K : Type} {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d)) (rows : List (Row e))
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily) :
    RawBipartiteInstance.HasSideIncidence
      (languageOfList side).toIndexedArityFamily
      (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)) hlocal ↔
    ∀ edge : Fin e, (sidePorts rows).count edge = 1 := by
  unfold RawBipartiteInstance.HasSideIncidence EdgeCSP.HasDegree
  constructor
  · intro hinc edge
    rw [← sideIncidenceDegree_rows side rows hlocal edge]
    exact hinc edge
  · intro hcount edge
    rw [sideIncidenceDegree_rows side rows hlocal edge]
    exact hcount edge

/-- A challenge-valid code is a validated code in the integrated foundation. -/
theorem rawCodeOfCode_wellFormed
    {K : Type} {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode)
    (hwell : code.WellFormed palette) :
    (rawCodeOfCode code).WellFormed
      (languageOfList palette.left).toIndexedArityFamily
      (languageOfList palette.right).toIndexedArityFamily := by
  obtain ⟨hleft, hright⟩ := rawCodeOfCode_sideWellFormed palette code hwell
  refine ⟨hleft, hright, ?_, ?_⟩
  · exact (sideIncidence_rows_iff palette.left code.left hleft).2 hwell.2.2.1
  · exact (sideIncidence_rows_iff palette.right code.right hright).2 hwell.2.2.2

/-- Foundation validation of a converted code implies the full challenge
validity predicate, including both ordered incidence counts. -/
theorem code_wellFormed_of_rawCodeOfCode_wellFormed
    {K : Type} {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode)
    (hwell : (rawCodeOfCode code).WellFormed
      (languageOfList palette.left).toIndexedArityFamily
      (languageOfList palette.right).toIndexedArityFamily) :
    code.WellFormed palette := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rows_valid_of_rawSide_wellFormed palette.left code.left
      hwell.leftWellFormed
  · exact rows_valid_of_rawSide_wellFormed palette.right code.right
      hwell.rightWellFormed
  · exact (sideIncidence_rows_iff palette.left code.left
      hwell.leftWellFormed).1 hwell.leftIncidence
  · exact (sideIncidence_rows_iff palette.right code.right
      hwell.rightWellFormed).1 hwell.rightIncidence

/-- The challenge and foundation validate exactly the same converted codes. -/
theorem code_wellFormed_iff_rawCodeOfCode_wellFormed
    {K : Type} {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode) :
    code.WellFormed palette ↔
      (rawCodeOfCode code).WellFormed
        (languageOfList palette.left).toIndexedArityFamily
        (languageOfList palette.right).toIndexedArityFamily := by
  constructor
  · exact rawCodeOfCode_wellFormed palette code
  · exact code_wellFormed_of_rawCodeOfCode_wellFormed palette code

/-- Validation of one concrete challenge code is decidable by the
foundation's finite label, arity, bound, and incidence checks. This does
not decide which complexity branch a fixed palette belongs to. -/
def codeWellFormedDecidable
    {K : Type} {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode) :
    Decidable (code.WellFormed palette) :=
  decidable_of_iff
    ((rawCodeOfCode code).WellFormed
      (languageOfList palette.left).toIndexedArityFamily
      (languageOfList palette.right).toIndexedArityFamily)
    (code_wellFormed_iff_rawCodeOfCode_wellFormed palette code).symm

private theorem heq_fun_fin_of_cast {m n : ℕ} {β : Type}
    (h : m = n) (f : Fin m → β) (g : Fin n → β)
    (hfg : ∀ i, f i = g (Fin.cast h i)) : HEq f g := by
  cases h
  apply heq_of_eq
  funext i
  simpa only [Fin.cast_eq_self] using hfg i

private theorem rowValue_eq_denote
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (rows : List (Row e))
    (hvalid : ∀ row ∈ rows, row.Valid side)
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (assignment : Fin e → Fin d) (i : Fin rows.length) :
    rowValue side assignment (rows.get i) =
      (languageOfList side).signature
        ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
          (Fin.cast (by simp) i))
        (fun port => assignment
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
            hlocal (Fin.cast (by simp) i) port)) := by
  obtain ⟨hlabel, harity⟩ := hvalid (rows.get i) (List.get_mem rows i)
  unfold rowValue
  rw [dite_eq_left hlabel, dite_eq_left harity]
  have hlabelEq :
      (⟨(rows.get i).label, hlabel⟩ : Fin side.length) =
        (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal
          (Fin.cast (by simp) i) := by
    apply Fin.ext
    exact (labelAt_rows side rows hlocal i).symm
  congr 1
  · exact congrArg side.get hlabelEq
  · apply heq_fun_fin_of_cast
      (congrArg (languageOfList side).arity hlabelEq)
    intro port
    apply congrArg assignment
    have hv := variableAt_rows side rows hlocal i
      (Fin.cast (congrArg (languageOfList side).arity hlabelEq) port)
    simpa only [Fin.cast, Fin.getElem_fin] using hv.symm

private theorem prod_fin_cast {K : Type} [CommMonoid K]
    {n m : ℕ} (h : n = m) (f : Fin m → K) :
    (∏ i : Fin n, f (Fin.cast h i)) = ∏ i : Fin m, f i := by
  cases h
  rfl

private theorem sideProduct_eq_denote
    {K : Type} [CommSemiring K] {d e : ℕ}
    (side : List (Undec.Core.Holant.Statement.Signature K d))
    (rows : List (Row e))
    (hvalid : ∀ row ∈ rows, row.Valid side)
    (hlocal : (CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).WellFormed
      (languageOfList side).toIndexedArityFamily)
    (assignment : Fin e → Fin d) :
    (rows.map (rowValue side assignment)).prod =
      ∏ index : Fin (rows.map rawConstraintOfRow).length,
        (languageOfList side).signature
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt
            hlocal index)
          (fun port => assignment
            ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
              hlocal index port)) := by
  have hmap :
      rows.map (rowValue side assignment) =
        List.ofFn (fun i : Fin rows.length => rowValue side assignment (rows.get i)) := by
    calc
      _ = (List.ofFn rows.get).map (rowValue side assignment) := by
        rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn]; rfl
  rw [hmap, Fin.prod_ofFn]
  calc
    (∏ i : Fin rows.length, rowValue side assignment (rows.get i)) =
      ∏ i : Fin rows.length,
        (languageOfList side).signature
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt
            hlocal (Fin.cast (by simp) i))
          (fun port => assignment
            ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
              hlocal (Fin.cast (by simp) i) port)) := by
        apply Finset.prod_congr rfl
        intro i _
        exact rowValue_eq_denote side rows hvalid hlocal assignment i
    _ = _ := prod_fin_cast
      (by simp : rows.length = (rows.map rawConstraintOfRow).length)
      (fun index : Fin (rows.map rawConstraintOfRow).length =>
        (languageOfList side).signature
          ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).labelAt hlocal index)
          (fun port => assignment
            ((CSP.RawInstance.mk e (rows.map rawConstraintOfRow)).variableAt
              hlocal index port)))

/-- Challenge and integrated foundation assign exactly the same value to
all valid codes, including nullary vertices and zero edges. -/
theorem holant_eq_denote
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Undec.Core.Holant.Statement.Palette K d)
    (code : Undec.Core.Holant.Statement.RawCode)
    (hwell : code.WellFormed palette) :
    holant palette code =
      ((rawCodeOfCode code).denote
        (languageOfList palette.left)
        (languageOfList palette.right)
        (rawCodeOfCode_wellFormed palette code hwell)).partitionFunction := by
  unfold holant BipartiteWeightedInstance.partitionFunction
    BipartiteWeightedInstance.assignmentWeight
    BipartiteWeightedInstance.leftAssignmentWeight
    BipartiteWeightedInstance.rightAssignmentWeight
  apply Finset.sum_congr rfl
  intro assignment _
  apply congrArg₂ (· * ·)
  · exact sideProduct_eq_denote palette.left code.left hwell.1
      (rawCodeOfCode_wellFormed palette code hwell).leftWellFormed assignment
  · exact sideProduct_eq_denote palette.right code.right hwell.2.1
      (rawCodeOfCode_wellFormed palette code hwell).rightWellFormed assignment

end Undec.Core.Holant.Bridge
