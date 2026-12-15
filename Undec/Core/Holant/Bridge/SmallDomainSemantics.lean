module

public import Undec.Core.Holant.Statement.CoordinateHeight
public import Mathlib.Tactic

/-!
# Exact Holant values on empty and singleton domains

On a singleton domain there is one edge assignment, so evaluation is a
product of row weights. On an empty domain with a positive edge count there
is no assignment and the value is zero. These formulas cover disconnected
codes, isolated vertices and nullary signatures without a planarity premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical

/-- With a singleton domain, every edge assignment is the constant zero
assignment, so the Holant sum has exactly one term. -/
theorem Presentation.holant_oneDomain_eq_rowWeights_prod
    (P : Presentation 1) (code : RawCode) :
    holant P.palette code =
      (P.rowWeights code (fun _ => (0 : Fin 1))).prod := by
  rw [P.holant_eq_sum_rowWeights]
  classical
  rw [Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- The only table entry relevant to a signature on the singleton domain. -/
def oneDomainSignatureWeight {K : Type}
    (signature : Signature K 1) : K :=
  signature.table (fun _ => 0)

/-- A total side-label lookup. Well-formed rows always take the present
branch; the zero fallback makes malformed labels harmless to the evaluator. -/
def oneDomainLabelWeight {K : Type} [Zero K]
    (side : List (Signature K 1)) (label : ℕ) : K :=
  if hlabel : label < side.length then
    oneDomainSignatureWeight (side.get ⟨label, hlabel⟩)
  else 0

theorem oneDomainLabelWeight_mem_fieldSideValues
    {K : Type} [Zero K]
    (side : List (Signature K 1)) (label : ℕ) :
    oneDomainLabelWeight side label ∈
      insert (0 : K) (fieldSideValues side) := by
  classical
  unfold oneDomainLabelWeight
  split_ifs with hlabel
  · apply Finset.mem_insert_of_mem
    unfold fieldSideValues
    apply Finset.mem_image.mpr
    exact ⟨⟨⟨label, hlabel⟩, fun _ => 0⟩,
      Finset.mem_univ _, rfl⟩
  · exact Finset.mem_insert_self _ _

theorem rowValue_oneDomain_eq_labelWeight_of_valid
    {K : Type} [Zero K] {e : ℕ}
    (side : List (Signature K 1)) (row : Row e)
    (hvalid : row.Valid side) :
    rowValue side (fun _ => (0 : Fin 1)) row =
      oneDomainLabelWeight side row.label := by
  obtain ⟨hlabel, harity⟩ := hvalid
  simp [rowValue, oneDomainLabelWeight,
    oneDomainSignatureWeight, hlabel, harity]

/-- The complete singleton-domain value is a product of fixed palette
entries selected by side and label. Port locations do not affect it. -/
theorem Presentation.holant_oneDomain_eq_label_product
    (P : Presentation 1) (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    holant P.palette code =
      ((code.left.map
        (fun row => oneDomainLabelWeight P.palette.left row.label)) ++
       (code.right.map
        (fun row => oneDomainLabelWeight P.palette.right row.label))).prod := by
  rw [P.holant_oneDomain_eq_rowWeights_prod]
  congr 1
  unfold Presentation.rowWeights
  congr 1
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_oneDomain_eq_labelWeight_of_valid
      P.palette.left row (hwell.1 row hrow)
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_oneDomain_eq_labelWeight_of_valid
      P.palette.right row (hwell.2.1 row hrow)

/-- A positive number of edges admits no assignments to the empty domain. -/
theorem Presentation.holant_zeroDomain_of_positive_edges
    (P : Presentation 0) (code : RawCode)
    (hedge : 0 < code.edgeCount) :
    holant P.palette code = 0 := by
  rw [P.holant_eq_sum_rowWeights]
  apply Finset.sum_eq_zero
  intro assignment _
  exact (assignment ⟨0, hedge⟩).elim0

/-- With no edges, even the empty domain has one assignment: the empty
function. Nullary vertex weights therefore remain in the product. -/
theorem Presentation.holant_zeroDomain_zero_edges
    (P : Presentation 0) (code : RawCode)
    (hedge : code.edgeCount = 0) :
    holant P.palette code =
      (P.rowWeights code (fun edge => (Fin.cast hedge edge).elim0)).prod := by
  rw [P.holant_eq_sum_rowWeights]
  classical
  haveI : IsEmpty (Fin code.edgeCount) := by
    rw [hedge]
    infer_instance
  haveI : Unique (Fin code.edgeCount → Fin 0) := inferInstance
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hassign :
      (default : Fin code.edgeCount → Fin 0) =
        (fun edge => (Fin.cast hedge edge).elim0) :=
    Subsingleton.elim _ _
  rw [hassign]

/-- The only possible nonzero table entry of an empty-domain signature
comes from arity zero. -/
def zeroDomainSignatureWeight {K : Type} [Zero K]
    (signature : Signature K 0) : K :=
  if harity : signature.arity = 0 then
    signature.table (fun port => (Fin.cast harity port).elim0)
  else 0

/-- A total empty-domain side-label lookup, with zero for absent labels. -/
def zeroDomainLabelWeight {K : Type} [Zero K]
    (side : List (Signature K 0)) (label : ℕ) : K :=
  if hlabel : label < side.length then
    zeroDomainSignatureWeight (side.get ⟨label, hlabel⟩)
  else 0

theorem zeroDomainLabelWeight_mem_fieldSideValues
    {K : Type} [Zero K]
    (side : List (Signature K 0)) (label : ℕ) :
    zeroDomainLabelWeight side label ∈
      insert (0 : K) (fieldSideValues side) := by
  classical
  unfold zeroDomainLabelWeight
  split_ifs with hlabel
  · unfold zeroDomainSignatureWeight
    split_ifs with harity
    · apply Finset.mem_insert_of_mem
      unfold fieldSideValues
      apply Finset.mem_image.mpr
      exact ⟨⟨⟨label, hlabel⟩,
        fun port => (Fin.cast harity port).elim0⟩,
        Finset.mem_univ _, rfl⟩
    · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_self _ _

theorem rowValue_zeroDomain_eq_labelWeight_of_valid
    {K : Type} [Zero K] {e : ℕ}
    (side : List (Signature K 0))
    (assignment : Fin e → Fin 0) (row : Row e)
    (hvalid : row.Valid side) :
    rowValue side assignment row =
      zeroDomainLabelWeight side row.label := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hports : row.ports = [] := by
    cases row.ports with
    | nil => rfl
    | cons port _ => exact (assignment port).elim0
  have hzero : (side.get ⟨row.label, hlabel⟩).arity = 0 := by
    simpa [hports] using harity.symm
  have hzero' : side[row.label].arity = 0 := by
    simpa only [List.get_eq_getElem] using hzero
  simp only [rowValue, zeroDomainLabelWeight,
    zeroDomainSignatureWeight, dite_eq_left hlabel]
  simp [hports, hzero']
  congr 1
  funext port
  exact (Fin.cast hzero' port).elim0

/-- With no edges, the empty-domain value is the product of the nullary
entries selected by all vertex labels. -/
theorem Presentation.holant_zeroDomain_zero_edges_eq_label_product
    (P : Presentation 0) (code : RawCode)
    (hedge : code.edgeCount = 0)
    (hwell : code.WellFormed P.palette) :
    holant P.palette code =
      ((code.left.map
        (fun row => zeroDomainLabelWeight P.palette.left row.label)) ++
       (code.right.map
        (fun row => zeroDomainLabelWeight P.palette.right row.label))).prod := by
  rw [P.holant_zeroDomain_zero_edges code hedge]
  congr 1
  unfold Presentation.rowWeights
  congr 1
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_zeroDomain_eq_labelWeight_of_valid
      P.palette.left _ row (hwell.1 row hrow)
  · apply List.map_congr_left
    intro row hrow
    exact rowValue_zeroDomain_eq_labelWeight_of_valid
      P.palette.right _ row (hwell.2.1 row hrow)

end Undec.Core.Holant.Statement
