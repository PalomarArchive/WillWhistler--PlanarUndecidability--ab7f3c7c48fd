module

public import Undec.Core.Holant.Statement.Defs

/-!
# Coefficient change for finite bipartite Holant

Mapping a fixed palette through a semiring homomorphism commutes with every
row weight and with the finite sum and product defining its Holant value.
This includes nullary rows, empty graphs and the empty domain.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

variable {K L : Type} [CommSemiring K] [CommSemiring L]
variable {d e : ℕ} (f : K →+* L)

/-- Coefficient change preserves the labels and arities accepted by a row. -/
theorem rowValid_map (side : List (Signature K d)) (row : Row e) :
    row.Valid (side.map (Signature.map f)) ↔ row.Valid side := by
  classical
  unfold Row.Valid
  constructor
  · rintro ⟨hlabel, harity⟩
    refine ⟨by simpa using hlabel, ?_⟩
    simpa [Signature.map, List.get_eq_getElem, List.getElem_map]
      using harity
  · rintro ⟨hlabel, harity⟩
    refine ⟨by simpa using hlabel, ?_⟩
    simpa [Signature.map, List.get_eq_getElem, List.getElem_map]
      using harity

/-- A code is well formed for a palette exactly when it is well formed
after a change of coefficient semiring. -/
theorem wellFormed_map_iff (palette : Palette K d) (code : RawCode) :
    code.WellFormed (palette.map f) ↔ code.WellFormed palette := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
    · intro row hmem
      exact (rowValid_map f palette.left row).mp (h.1 row hmem)
    · intro row hmem
      exact (rowValid_map f palette.right row).mp (h.2.1 row hmem)
  · intro h
    refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
    · intro row hmem
      exact (rowValid_map f palette.left row).mpr (h.1 row hmem)
    · intro row hmem
      exact (rowValid_map f palette.right row).mpr (h.2.1 row hmem)

private theorem rowValue_cons_succ (s : Signature K d)
    (side : List (Signature K d)) (assignment : Fin e → Fin d)
    (label : ℕ) (ports : List (Fin e)) :
    rowValue (s :: side) assignment ⟨label + 1, ports⟩ =
      rowValue side assignment ⟨label, ports⟩ := by
  classical
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- Mapping a signature palette maps each row weight, even for malformed rows. -/
theorem rowValue_map (side : List (Signature K d))
    (assignment : Fin e → Fin d) (row : Row e) :
    rowValue (side.map (Signature.map f)) assignment row =
      f (rowValue side assignment row) := by
  classical
  induction side generalizing row with
  | nil => simp [rowValue]
  | cons s side ih =>
      cases row with
      | mk label ports =>
          cases label with
          | zero =>
              cases s with
              | mk arity table =>
                  by_cases h : ports.length = arity
                  · simp [rowValue, Signature.map, h, List.get_eq_getElem,
                      List.getElem_cons_zero]
                    rfl
                  · simp [rowValue, Signature.map, h, List.get_eq_getElem,
                      List.getElem_cons_zero]
          | succ label =>
              simpa only [List.map_cons, rowValue_cons_succ]
                using ih ⟨label, ports⟩

private theorem rowValues_prod_map (side : List (Signature K d))
    (assignment : Fin e → Fin d) (rows : List (Row e)) :
    (rows.map (rowValue (side.map (Signature.map f)) assignment)).prod =
      f ((rows.map (rowValue side assignment)).prod) := by
  induction rows with
  | nil => simp
  | cons row rows ih => simp [rowValue_map, ih]

/-- A semiring homomorphism commutes with the bipartite Holant sum. -/
theorem holant_map (palette : Palette K d) (code : RawCode) :
    holant (palette.map f) code = f (holant palette code) := by
  classical
  unfold holant
  simp only [Palette.map, map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  simp [rowValues_prod_map]

/-- The exact value presented over a number field denotes the intended
algebraic-number value on the same finite input code. -/
theorem Presentation.holant_denotation (P : Presentation d) (code : RawCode) :
    holant P.denotation code = P.intoQbar (holant P.palette code) := by
  change holant (P.palette.map P.intoQbar) code =
    P.intoQbar (holant P.palette code)
  exact holant_map P.intoQbar P.palette code

end Undec.Core.Holant.Statement
