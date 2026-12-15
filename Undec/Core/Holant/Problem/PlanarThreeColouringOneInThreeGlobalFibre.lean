module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscGuardedFibre
public import Undec.Core.Holant.Problem.CountingOneInThreeCNF
public import Mathlib.Data.Fintype.Perm

/-!
# One common frame across all guarded clause fibres

The local guarded cell has zero or one colouring for a fixed frame and
three Boolean inputs.  This file composes one copy per *occurrence
row* of a finite positive one-in-three formula.  Repeated variables
are read from one assignment, and all clauses use one colour frame.

The product is a semantic target for a future physical map
decomposition.  It makes no claim that arbitrary separately embedded
cells have the required planar corridors or form an official query.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical BigOperators

namespace PositiveOneInThreeCNF

/-- The three source bits of the clause at a numeric occurrence row. -/
def rowBits (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool)
    (row : Fin formula.clauses.length) : Fin 3 → Bool :=
  let clause := formula.clauses.get row
  ![bits clause.1, bits clause.2.1, bits clause.2.2]

/-- All local eleven-vertex guarded fibres, with one common colour
frame and one common assignment to the numbered variables. -/
def GlobalGuardedClauseFibre (formula : PositiveOneInThreeCNF)
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool) :=
  (row : Fin formula.clauses.length) →
    OneInThreeClauseGuardedFibre frame (formula.rowBits bits row)

/-- Formula satisfaction is exactly satisfaction of every numbered
clause occurrence row, including rows with repeated variables. -/
theorem satisfies_iff_all_rows (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) :
    formula.Satisfies bits ↔
      ∀ row : Fin formula.clauses.length,
        OneInThree (formula.rowBits bits row 0)
          (formula.rowBits bits row 1)
          (formula.rowBits bits row 2) := by
  unfold Satisfies
  rw [List.forall_mem_iff_get]
  rfl

/-- For fixed global frame and source assignment, the product of all
physical guarded clause fibres has cardinality one exactly when the
whole numbered formula is satisfied. -/
theorem globalGuardedClauseFibre_card
    (formula : PositiveOneInThreeCNF)
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool) :
    Nat.card (formula.GlobalGuardedClauseFibre frame bits) =
      if formula.Satisfies bits then 1 else 0 := by
  classical
  letI (row : Fin formula.clauses.length) :
      Fintype (OneInThreeClauseGuardedFibre
        frame (formula.rowBits bits row)) := by
    unfold OneInThreeClauseGuardedFibre
    infer_instance
  letI : Fintype (formula.GlobalGuardedClauseFibre frame bits) := by
    unfold GlobalGuardedClauseFibre
    infer_instance
  rw [Nat.card_eq_fintype_card]
  unfold GlobalGuardedClauseFibre
  rw [Fintype.card_pi]
  have hlocal (row : Fin formula.clauses.length) :
      Fintype.card (OneInThreeClauseGuardedFibre
        frame (formula.rowBits bits row)) =
        if OneInThree (formula.rowBits bits row 0)
            (formula.rowBits bits row 1)
            (formula.rowBits bits row 2) then 1 else 0 := by
    simpa only [Nat.card_eq_fintype_card] using
      oneInThreeClauseGuardedFibre_card frame (formula.rowBits bits row)
  by_cases hsat : formula.Satisfies bits
  · have hall := (formula.satisfies_iff_all_rows bits).mp hsat
    simp [hsat, hlocal, hall]
  · have hnot : ¬ ∀ row : Fin formula.clauses.length,
        OneInThree (formula.rowBits bits row 0)
          (formula.rowBits bits row 1)
          (formula.rowBits bits row 2) :=
      mt (formula.satisfies_iff_all_rows bits).mpr hsat
    push Not at hnot
    obtain ⟨row, hrow⟩ := hnot
    have hzero : Fintype.card
        (OneInThreeClauseGuardedFibre frame
          (formula.rowBits bits row)) = 0 := by
      rw [hlocal]
      simp [hrow]
    rw [ite_eq_right hsat]
    exact Finset.prod_eq_zero (Finset.mem_univ row) hzero

/-- The frame, complete assignment, and one local physical fibre per
clause form the global semantic model for guarded open substitution. -/
def GlobalFramedGuardedFibre (formula : PositiveOneInThreeCNF) :=
  Σ frame : Equiv.Perm (Fin 3),
    Σ bits : Fin formula.varCount → Bool,
      formula.GlobalGuardedClauseFibre frame bits

/-- The sole global colour-permutation factor is six, independently
of the number of repeated clause occurrences or variables. -/
theorem globalFramedGuardedFibre_card
    (formula : PositiveOneInThreeCNF) :
    Nat.card formula.GlobalFramedGuardedFibre =
      6 * formula.count := by
  classical
  letI (frame : Equiv.Perm (Fin 3))
      (bits : Fin formula.varCount → Bool) :
      Fintype (formula.GlobalGuardedClauseFibre frame bits) := by
    unfold GlobalGuardedClauseFibre OneInThreeClauseGuardedFibre
    infer_instance
  letI : Fintype formula.GlobalFramedGuardedFibre := by
    unfold GlobalFramedGuardedFibre
    infer_instance
  rw [Nat.card_eq_fintype_card]
  simp only [GlobalFramedGuardedFibre, Fintype.card_sigma]
  have hlocal (frame : Equiv.Perm (Fin 3))
      (bits : Fin formula.varCount → Bool) :
      Fintype.card (formula.GlobalGuardedClauseFibre frame bits) =
        if formula.Satisfies bits then 1 else 0 := by
    simpa only [Nat.card_eq_fintype_card] using
      formula.globalGuardedClauseFibre_card frame bits
  simp_rw [hlocal]
  have hframe : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    norm_num [Fintype.card_perm]
  calc
    (∑ _frame : Equiv.Perm (Fin 3),
      ∑ bits : Fin formula.varCount → Bool,
        if formula.Satisfies bits then 1 else 0) =
        ∑ _frame : Equiv.Perm (Fin 3), formula.count := by
          simp only [PositiveOneInThreeCNF.count]
    _ = 6 * formula.count := by simp [hframe]

end PositiveOneInThreeCNF

end Undec.Core.Holant.Problem
