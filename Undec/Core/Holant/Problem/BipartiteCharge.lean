module

public import Undec.Core.Holant.Statement.Defs
public import Mathlib.Tactic

/-!
# Charge balance for bipartite Holant instances

An edge has one port on each side. Give its left occurrence charge
`q` and its right occurrence charge `-q`. Their total is zero for
every edge assignment. This finite counting identity works for all
well-formed inputs; planarity plays no role.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

/-- The charge of one row under an edge assignment. -/
def rowCharge {d e : ℕ} (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (row : Row e) : ℤ :=
  (row.ports.map (fun edge => q (assignment edge))).sum

/-- The total charge contributed by one vertex class. -/
def sideCharge {d e : ℕ} (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (rows : List (Row e)) : ℤ :=
  (rows.map (rowCharge q assignment)).sum

/-- The port-list and finite-index forms of a row's charge agree. -/
theorem rowCharge_eq_finset_sum {d e : ℕ} (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (row : Row e) :
    rowCharge q assignment row =
      ∑ i : Fin row.ports.length,
        q (assignment (row.ports.get i)) := by
  unfold rowCharge
  rw [← List.sum_ofFn]
  nth_rewrite 1 [← List.ofFn_get row.ports]
  rw [List.map_ofFn]
  rfl

/-- Summing at vertices equals summing over the side's port list. -/
theorem sideCharge_eq_sidePorts {d e : ℕ} (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (rows : List (Row e)) :
    sideCharge q assignment rows =
      ((sidePorts rows).map (fun edge => q (assignment edge))).sum := by
  induction rows with
  | nil => simp [sideCharge, sidePorts]
  | cons row rest ih =>
      simp only [sideCharge, rowCharge, sidePorts,
        List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append]
      simpa [sideCharge, sidePorts] using ih

/-- A well-formed side contains every edge exactly once, so its charge
is the charge sum over the physical edges. -/
theorem sideCharge_eq_edgeCharge {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette)
    (q : Fin d → ℤ) (assignment : Fin code.edgeCount → Fin d) :
    sideCharge q assignment code.left =
        ((List.finRange code.edgeCount).map
          (fun edge => q (assignment edge))).sum ∧
      sideCharge q assignment code.right =
        ((List.finRange code.edgeCount).map
          (fun edge => q (assignment edge))).sum := by
  have hleft : (sidePorts code.left).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.1 edge, List.count_finRange]
  have hright : (sidePorts code.right).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.2 edge, List.count_finRange]
  constructor
  · rw [sideCharge_eq_sidePorts]
    exact (hleft.map (fun edge => q (assignment edge))).sum_eq
  · rw [sideCharge_eq_sidePorts]
    exact (hright.map (fun edge => q (assignment edge))).sum_eq

/-- The signed charges of the two vertex classes cancel on every
complete edge assignment. -/
theorem bipartiteCharge_balance {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette)
    (q : Fin d → ℤ) (assignment : Fin code.edgeCount → Fin d) :
    sideCharge q assignment code.left +
      sideCharge (fun colour => -q colour) assignment code.right = 0 := by
  obtain ⟨hleft, hright⟩ :=
    sideCharge_eq_edgeCharge palette code hcode q assignment
  obtain ⟨_, hrightNeg⟩ :=
    sideCharge_eq_edgeCharge palette code hcode
      (fun colour => -q colour) assignment
  rw [hleft, hrightNeg]
  induction List.finRange code.edgeCount with
  | nil => simp
  | cons edge rest ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- If every supported row has nonpositive signed charge and one
present row has strictly negative charge whenever it contributes,
the closed Holant value is zero. This includes nullary rows and all
disconnected and nonplanar codes. -/
theorem holant_eq_zero_of_one_sided_charge
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette) (q : Fin d → ℤ)
    (hleft : ∀ (assignment : Fin code.edgeCount → Fin d)
      (row : Row code.edgeCount), row ∈ code.left →
        rowValue palette.left assignment row ≠ 0 →
        rowCharge q assignment row ≤ 0)
    (hright : ∀ (assignment : Fin code.edgeCount → Fin d)
      (row : Row code.edgeCount), row ∈ code.right →
        rowValue palette.right assignment row ≠ 0 →
        rowCharge (fun colour => -q colour) assignment row ≤ 0)
    (hstrict :
      (∃ row ∈ code.left,
        ∀ assignment : Fin code.edgeCount → Fin d,
          rowValue palette.left assignment row ≠ 0 →
            rowCharge q assignment row < 0) ∨
      (∃ row ∈ code.right,
        ∀ assignment : Fin code.edgeCount → Fin d,
          rowValue palette.right assignment row ≠ 0 →
            rowCharge (fun colour => -q colour) assignment row < 0)) :
    holant palette code = 0 := by
  unfold holant
  apply Finset.sum_eq_zero
  intro assignment _
  let leftValue :=
    (code.left.map (rowValue palette.left assignment)).prod
  let rightValue :=
    (code.right.map (rowValue palette.right assignment)).prod
  by_contra hterm
  have hleftValue : leftValue ≠ 0 := by
    intro hz
    exact hterm (by simp [leftValue, hz])
  have hrightValue : rightValue ≠ 0 := by
    intro hz
    exact hterm (by simp [rightValue, hz])
  have hleftRow (row : Row code.edgeCount) (hr : row ∈ code.left) :
      rowValue palette.left assignment row ≠ 0 := by
    intro hz
    apply hleftValue
    apply List.prod_eq_zero
    simpa only [hz] using
      (List.mem_map_of_mem (f := rowValue palette.left assignment) hr)
  have hrightRow (row : Row code.edgeCount) (hr : row ∈ code.right) :
      rowValue palette.right assignment row ≠ 0 := by
    intro hz
    apply hrightValue
    apply List.prod_eq_zero
    simpa only [hz] using
      (List.mem_map_of_mem (f := rowValue palette.right assignment) hr)
  have hleftLE : sideCharge q assignment code.left ≤ 0 := by
    unfold sideCharge
    simpa using (List.sum_le_sum
      (l := code.left) (f := rowCharge q assignment)
      (g := fun _ => (0 : ℤ))
      (fun row hr => hleft assignment row hr (hleftRow row hr)))
  have hrightLE :
      sideCharge (fun colour => -q colour) assignment code.right ≤ 0 := by
    unfold sideCharge
    simpa using (List.sum_le_sum
      (l := code.right)
      (f := rowCharge (fun colour => -q colour) assignment)
      (g := fun _ => (0 : ℤ))
      (fun row hr => hright assignment row hr (hrightRow row hr)))
  have hbalance := bipartiteCharge_balance palette code hcode q assignment
  rcases hstrict with ⟨row, hr, hrow⟩ | ⟨row, hr, hrow⟩
  · have hleftLT : sideCharge q assignment code.left < 0 := by
      unfold sideCharge
      simpa using (List.sum_lt_sum
        (l := code.left) (rowCharge q assignment)
        (fun _ => (0 : ℤ))
        (fun other ho => hleft assignment other ho (hleftRow other ho))
        ⟨row, hr, hrow assignment (hleftRow row hr)⟩)
    omega
  · have hrightLT :
        sideCharge (fun colour => -q colour) assignment code.right < 0 := by
      unfold sideCharge
      simpa using (List.sum_lt_sum
        (l := code.right)
        (rowCharge (fun colour => -q colour) assignment)
        (fun _ => (0 : ℤ))
        (fun other ho => hright assignment other ho (hrightRow other ho))
        ⟨row, hr, hrow assignment (hrightRow row hr)⟩)
    omega

end Undec.Core.Holant.Problem
