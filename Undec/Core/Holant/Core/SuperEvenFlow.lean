module

public import Undec.Core.Holant.Statement.Defs
public import Undec.Core.Holant.Core.F2MaskExtension

/-!
# Even parity flows on a bipartite code

The parity bits of any nonzero term of an even-tensor Holant
contraction satisfy one binary conservation equation at each vertex.
This module packages those equations as a linear subspace of edge bits.
The planar Koszul phase will be studied on this space.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement

/-- Sum of binary edge values in a row's ordered port list. Repeated
ports count with multiplicity, as in the tensor coefficient. -/
def rowParitySum {e : ℕ} (row : Row e)
    (bits : Fin e → ZMod 2) : ZMod 2 :=
  ∑ i : Fin row.ports.length, bits (row.ports.get i)

/-- Edge bits with even total parity at every vertex on both shores. -/
def evenEdgeFlows (code : RawCode) :
    Submodule (ZMod 2) (Fin code.edgeCount → ZMod 2) where
  carrier := {bits |
    (∀ row ∈ code.left, rowParitySum row bits = 0) ∧
      (∀ row ∈ code.right, rowParitySum row bits = 0)}
  zero_mem' := by
    constructor <;> intro row hrow <;>
      simp [rowParitySum]
  add_mem' := by
    intro first second hfirst hsecond
    constructor
    · intro row hrow
      simp only [rowParitySum, Pi.add_apply,
        Finset.sum_add_distrib]
      have hf := hfirst.1 row hrow
      have hg := hsecond.1 row hrow
      simp only [rowParitySum] at hf hg
      rw [hf, hg]
      simp
    · intro row hrow
      simp only [rowParitySum, Pi.add_apply,
        Finset.sum_add_distrib]
      have hf := hfirst.2 row hrow
      have hg := hsecond.2 row hrow
      simp only [rowParitySum] at hf hg
      rw [hf, hg]
      simp
  smul_mem' := by
    intro scalar bits hbits
    constructor
    · intro row hrow
      simp only [rowParitySum, Pi.smul_apply]
      rw [← Finset.smul_sum]
      have h := hbits.1 row hrow
      simp only [rowParitySum] at h
      rw [h]
      simp
    · intro row hrow
      simp only [rowParitySum, Pi.smul_apply]
      rw [← Finset.smul_sum]
      have h := hbits.2 row hrow
      simp only [rowParitySum] at h
      rw [h]
      simp

/-- The binary parity vector of an assignment in a graded basis. -/
def assignmentOddBits {d : ℕ} (Γ : Grading d)
    {e : ℕ} (assignment : Fin e → Fin d) :
    Fin e → ZMod 2 :=
  fun edge => if Γ.odd (assignment edge) then 1 else 0

/-- The binary row sum is the natural count of odd letters modulo two. -/
theorem rowParitySum_assignmentOddBits
    {d e : ℕ} (Γ : Grading d)
    (row : Row e) (assignment : Fin e → Fin d) :
    rowParitySum row (assignmentOddBits Γ assignment) =
      ((∑ i : Fin row.ports.length,
        if Γ.odd (assignment (row.ports.get i)) then
          (1 : ℕ) else 0) : ZMod 2) := by
  simp [rowParitySum, assignmentOddBits]

/-- A nonzero coefficient of an even graded signature forces zero
binary parity at that vertex. -/
theorem rowParitySum_zero_of_nonzero_coefficient
    {K : Type} [CommRing K] {d e : ℕ} {Γ : Grading d}
    (sig : SuperSignature K Γ) (row : Row e)
    (harity : row.ports.length = sig.arity)
    (assignment : Fin e → Fin d)
    (hnonzero : sig.table
      (fun i => assignment
        (row.ports.get ⟨i.val, by simp [harity]⟩)) ≠ 0) :
    rowParitySum row (assignmentOddBits Γ assignment) = 0 := by
  let x : Fin sig.arity → Fin d :=
    fun i => assignment
      (row.ports.get ⟨i.val, by simp [harity]⟩)
  let count : ℕ := ∑ i : Fin sig.arity,
    if Γ.odd (x i) then (1 : ℕ) else 0
  have hpar : count % 2 = 0 := by
    by_contra hzero
    have hone : count % 2 = 1 := by
      omega
    exact hnonzero (sig.parityEven x hone)
  have hcast : (count : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr
      (Nat.even_iff.mpr hpar)
  rw [rowParitySum_assignmentOddBits]
  have hslot :
      (∑ i : Fin row.ports.length,
        if Γ.odd (assignment (row.ports.get i)) then
          (1 : ZMod 2) else 0) =
        ∑ i : Fin sig.arity,
          if Γ.odd (x i) then (1 : ZMod 2) else 0 := by
    apply Finset.sum_equiv (Fin.castOrderIso harity).toEquiv
      (by simp)
    intro i hi
    rfl
  have hcast' :
      (∑ i : Fin sig.arity,
        if Γ.odd (x i) then (1 : ZMod 2) else 0) = 0 := by
    simpa [count, Nat.cast_sum] using hcast
  simpa [Nat.cast_sum] using hslot.trans hcast'

private def rowTableValue
    {K : Type} [Zero K] {d e : ℕ}
    (sig : Signature K d) (ports : List (Fin e))
    (assignment : Fin e → Fin d) : K :=
  if harity : ports.length = sig.arity then
    sig.table (fun i => assignment
      (ports.get ⟨i.val, by simp [harity]⟩))
  else 0

private theorem rowValue_of_label
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d))
    (row : Row e) (assignment : Fin e → Fin d)
    (hlabel : row.label < side.length) :
    rowValue side assignment row =
      rowTableValue (side.get ⟨row.label, hlabel⟩)
        row.ports assignment := by
  simp only [rowValue, dite_eq_left hlabel, rowTableValue]

/-- A valid row with a nonzero graded coefficient satisfies its local
binary parity equation. -/
theorem rowParitySum_zero_of_nonzero_rowValue
    {K : Type} [CommRing K] {d e : ℕ} {Γ : Grading d}
    (side : List (SuperSignature K Γ))
    (row : Row e)
    (hvalid : row.Valid (side.map SuperSignature.erase))
    (assignment : Fin e → Fin d)
    (hnonzero :
      rowValue (side.map SuperSignature.erase) assignment row ≠ 0) :
    rowParitySum row (assignmentOddBits Γ assignment) = 0 := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hsource : row.label < side.length := by
    simpa using hlabel
  have hsourceArity : row.ports.length =
      (side.get ⟨row.label, hsource⟩).arity := by
    simpa [List.get_eq_getElem, SuperSignature.erase] using harity
  have htable :
      (side.get ⟨row.label, hsource⟩).table
        (fun i => assignment
          (row.ports.get ⟨i.val, by simp [hsourceArity]⟩)) ≠ 0 := by
    rw [rowValue_of_label _ _ _ hlabel] at hnonzero
    have hm :
        (side.map SuperSignature.erase).get
          ⟨row.label, hlabel⟩ =
        (side.get ⟨row.label, hsource⟩).erase := by
      simp [List.get_eq_getElem]
    rw [hm] at hnonzero
    simpa [rowTableValue, hsourceArity,
      SuperSignature.erase] using hnonzero
  exact rowParitySum_zero_of_nonzero_coefficient
    (side.get ⟨row.label, hsource⟩) row
      hsourceArity assignment htable

/-- Every nonzero term of a well-formed even graded contraction has an
even binary parity flow. This is the exact support condition needed to
linearize the Koszul sign on the plane. -/
theorem assignmentOddBits_mem_evenEdgeFlows_of_nonzero_weight
    {K : Type} [Field K] {d : ℕ} {Γ : Grading d}
    (palette : SuperPalette K Γ) (code : RawCode)
    (hcode : code.WellFormed palette.erase)
    (assignment : Fin code.edgeCount → Fin d)
    (hweight :
      (code.left.map
          (rowValue palette.erase.left assignment)).prod *
        (code.right.map
          (rowValue palette.erase.right assignment)).prod ≠ 0) :
    assignmentOddBits Γ assignment ∈ evenEdgeFlows code := by
  have hleftProd :
      (code.left.map
        (rowValue palette.erase.left assignment)).prod ≠ 0 := by
    intro hzero
    exact hweight (by rw [hzero, zero_mul])
  have hrightProd :
      (code.right.map
        (rowValue palette.erase.right assignment)).prod ≠ 0 := by
    intro hzero
    exact hweight (by rw [hzero, mul_zero])
  change
    (∀ row ∈ code.left,
      rowParitySum row (assignmentOddBits Γ assignment) = 0) ∧
    (∀ row ∈ code.right,
      rowParitySum row (assignmentOddBits Γ assignment) = 0)
  constructor
  · intro row hrow
    have hrowNonzero :
        rowValue palette.erase.left assignment row ≠ 0 := by
      intro hzero
      have hmem :
          rowValue palette.erase.left assignment row ∈
            code.left.map (rowValue palette.erase.left assignment) :=
        List.mem_map_of_mem hrow
      rw [hzero] at hmem
      exact hleftProd (List.prod_eq_zero_iff.mpr hmem)
    exact rowParitySum_zero_of_nonzero_rowValue
      palette.left row (hcode.1 row hrow)
        assignment hrowNonzero
  · intro row hrow
    have hrowNonzero :
        rowValue palette.erase.right assignment row ≠ 0 := by
      intro hzero
      have hmem :
          rowValue palette.erase.right assignment row ∈
            code.right.map (rowValue palette.erase.right assignment) :=
        List.mem_map_of_mem hrow
      rw [hzero] at hmem
      exact hrightProd (List.prod_eq_zero_iff.mpr hmem)
    exact rowParitySum_zero_of_nonzero_rowValue
      palette.right row (hcode.2.1 row hrow)
        assignment hrowNonzero

end Undec.Core.Holant.Core
