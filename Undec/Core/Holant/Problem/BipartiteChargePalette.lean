module

public import Undec.Core.Holant.Problem.BipartiteCharge

/-!
# Finite-table charge conditions for bipartite palettes

The support conditions below concern the finite signature tables,
not a particular instance. They imply the row-level charge bounds
used in the closed vanishing theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- A signature's nonzero entries all have nonpositive charge. -/
def Signature.NonpositiveCharge {K : Type} [Zero K] {d : ℕ}
    (q : Fin d → ℤ) (signature : Signature K d) : Prop :=
  ∀ colours : Fin signature.arity → Fin d,
    signature.table colours ≠ 0 →
      (∑ i : Fin signature.arity, q (colours i)) ≤ 0

/-- A signature's nonzero entries all have strictly negative charge. -/
def Signature.NegativeCharge {K : Type} [Zero K] {d : ℕ}
    (q : Fin d → ℤ) (signature : Signature K d) : Prop :=
  ∀ colours : Fin signature.arity → Fin d,
    signature.table colours ≠ 0 →
      (∑ i : Fin signature.arity, q (colours i)) < 0

end Undec.Core.Holant.Statement

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

/-- Reading the charge from a well-formed row's port list is the same
as reading it from the corresponding signature-table argument. -/
theorem rowCharge_eq_signatureArgumentCharge
    {K : Type} {d e : ℕ}
    (side : List (Signature K d)) (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (row : Row e)
    (hlabel : row.label < side.length)
    (hlen : row.ports.length = (side.get ⟨row.label, hlabel⟩).arity) :
    rowCharge q assignment row =
      ∑ i : Fin (side.get ⟨row.label, hlabel⟩).arity,
        q (assignment
          (row.ports.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)) := by
  rw [rowCharge_eq_finset_sum]
  apply Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv
  · intro i
    simp
  · intro i _
    rfl

/-- On a valid row, `rowValue` reads exactly the finite table selected
by the row label and its ordered port assignments. -/
theorem rowValue_eq_signatureTable
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d))
    (assignment : Fin e → Fin d) (row : Row e)
    (hlabel : row.label < side.length)
    (hlen : row.ports.length = (side.get ⟨row.label, hlabel⟩).arity) :
    rowValue side assignment row =
      (side.get ⟨row.label, hlabel⟩).table
        (fun i => assignment
          (row.ports.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)) := by
  simp [rowValue, hlabel, hlen]

/-- Nonpositive support charge in each finite table implies the
corresponding inequality at every valid row. -/
theorem rowCharge_nonpositive_of_signature
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (q : Fin d → ℤ)
    (hsignatures : ∀ signature ∈ side,
      signature.NonpositiveCharge q)
    (assignment : Fin e → Fin d) (row : Row e)
    (hvalid : row.Valid side)
    (hnonzero : rowValue side assignment row ≠ 0) :
    rowCharge q assignment row ≤ 0 := by
  obtain ⟨hlabel, hlen⟩ := hvalid
  let signature := side.get ⟨row.label, hlabel⟩
  let colours : Fin signature.arity → Fin d :=
    fun i => assignment
      (row.ports.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)
  have htable : signature.table colours ≠ 0 := by
    simpa only [signature, colours,
      rowValue_eq_signatureTable side assignment row hlabel hlen] using
      hnonzero
  rw [rowCharge_eq_signatureArgumentCharge
    side q assignment row hlabel hlen]
  exact hsignatures signature (List.get_mem side ⟨row.label, hlabel⟩)
    colours htable

/-- Strictly negative support charge transfers to a valid row. -/
theorem rowCharge_negative_of_signature
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (row : Row e)
    (hlabel : row.label < side.length)
    (hlen : row.ports.length = (side.get ⟨row.label, hlabel⟩).arity)
    (hnegative : (side.get ⟨row.label, hlabel⟩).NegativeCharge q)
    (hnonzero : rowValue side assignment row ≠ 0) :
    rowCharge q assignment row < 0 := by
  let signature := side.get ⟨row.label, hlabel⟩
  let colours : Fin signature.arity → Fin d :=
    fun i => assignment
      (row.ports.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)
  have htable : signature.table colours ≠ 0 := by
    simpa only [signature, colours,
      rowValue_eq_signatureTable side assignment row hlabel hlen] using
      hnonzero
  rw [rowCharge_eq_signatureArgumentCharge
    side q assignment row hlabel hlen]
  exact hnegative colours htable

/-- A finite bipartite palette whose tables have one-sided charge
support has zero value on any well-formed input using a strictly
negative signature. The proof does not use planarity or a bound on
the number of vertices. -/
theorem holant_eq_zero_of_palette_one_sided_charge
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette) (q : Fin d → ℤ)
    (hleft : ∀ signature ∈ palette.left,
      signature.NonpositiveCharge q)
    (hright : ∀ signature ∈ palette.right,
      signature.NonpositiveCharge (fun colour => -q colour))
    (hstrict :
      (∃ row ∈ code.left,
        ∃ hlabel : row.label < palette.left.length,
          (palette.left.get ⟨row.label, hlabel⟩).NegativeCharge q) ∨
      (∃ row ∈ code.right,
        ∃ hlabel : row.label < palette.right.length,
          (palette.right.get ⟨row.label, hlabel⟩).NegativeCharge
            (fun colour => -q colour))) :
    holant palette code = 0 := by
  apply holant_eq_zero_of_one_sided_charge palette code hcode q
  · intro assignment row hr hnonzero
    exact rowCharge_nonpositive_of_signature
      palette.left q hleft assignment row (hcode.1 row hr) hnonzero
  · intro assignment row hr hnonzero
    exact rowCharge_nonpositive_of_signature
      palette.right (fun colour => -q colour) hright
      assignment row (hcode.2.1 row hr) hnonzero
  · rcases hstrict with ⟨row, hr, hlabel, hnegative⟩ |
      ⟨row, hr, hlabel, hnegative⟩
    · left
      refine ⟨row, hr, ?_⟩
      intro assignment hnonzero
      obtain ⟨hlabel', hlen⟩ := hcode.1 row hr
      have hnegative' :
          (palette.left.get ⟨row.label, hlabel'⟩).NegativeCharge q := by
        simpa using hnegative
      exact rowCharge_negative_of_signature
        palette.left q assignment row hlabel' hlen
        hnegative' hnonzero
    · right
      refine ⟨row, hr, ?_⟩
      intro assignment hnonzero
      obtain ⟨hlabel', hlen⟩ := hcode.2.1 row hr
      have hnegative' :
          (palette.right.get ⟨row.label, hlabel'⟩).NegativeCharge
            (fun colour => -q colour) := by
        simpa using hnegative
      exact rowCharge_negative_of_signature
        palette.right (fun colour => -q colour)
        assignment row hlabel' hlen hnegative' hnonzero

/-- If all signatures on both sides have strictly negative signed
charge, every nonempty well-formed closed input has value zero. -/
theorem holant_eq_zero_of_strict_bipartite_charge
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (hcode : code.WellFormed palette) (q : Fin d → ℤ)
    (hleft : ∀ signature ∈ palette.left,
      signature.NegativeCharge q)
    (hright : ∀ signature ∈ palette.right,
      signature.NegativeCharge (fun colour => -q colour))
    (hnonempty : code.left ≠ [] ∨ code.right ≠ []) :
    holant palette code = 0 := by
  apply holant_eq_zero_of_palette_one_sided_charge
    palette code hcode q
  · intro signature hs colours hn
    exact le_of_lt (hleft signature hs colours hn)
  · intro signature hs colours hn
    exact le_of_lt (hright signature hs colours hn)
  · rcases hnonempty with hl | hr
    · obtain ⟨row, rest, hrows⟩ := List.exists_cons_of_ne_nil hl
      left
      have hrow : row ∈ code.left := by simp [hrows]
      obtain ⟨hlabel, _⟩ := hcode.1 row hrow
      exact ⟨row, hrow, hlabel,
        hleft _ (List.get_mem palette.left ⟨row.label, hlabel⟩)⟩
    · obtain ⟨row, rest, hrows⟩ := List.exists_cons_of_ne_nil hr
      right
      have hrow : row ∈ code.right := by simp [hrows]
      obtain ⟨hlabel, _⟩ := hcode.2.1 row hrow
      exact ⟨row, hrow, hlabel,
        hright _ (List.get_mem palette.right ⟨row.label, hlabel⟩)⟩

end Undec.Core.Holant.Problem
