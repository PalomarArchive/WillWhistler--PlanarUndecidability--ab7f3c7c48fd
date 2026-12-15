module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverSplice
public import Undec.Core.Holant.Problem.CountingOneInThreeWordProgram

/-!
# Numeric rows for a one-in-three crossover splice

These total operations on natural-number rows are the exact intended
semantics of the physical writer. Separate finite-bound theorems show
their output is the public word of the typed, parsimonious splice.
Out-of-range numeric sites remain a total operation; the typed theorem
uses in-range `OccurrenceSite`s.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreeSpliceRaw

open Undec.Core.Holant.Statement
open PositiveOneInThreeCNF

/-- Read one of three numbered occurrences; invalid slots return the
first one so the numeric operation is total. -/
def rawEntry (clause : ℕ × ℕ × ℕ) (slot : ℕ) : ℕ :=
  if slot = 0 then clause.1
  else if slot = 1 then clause.2.1
  else clause.2.2

/-- The numeric value of one substituted clause occurrence. -/
def spliceEntry (n : ℕ) (first second : ℕ × ℕ)
    (row slot old : ℕ) : ℕ :=
  if (row, slot) = first then n
  else if (row, slot) = second then n + 1
  else old

def spliceClause (n : ℕ) (first second : ℕ × ℕ)
    (row : ℕ) (clause : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (spliceEntry n first second row 0 clause.1,
   spliceEntry n first second row 1 clause.2.1,
   spliceEntry n first second row 2 clause.2.2)

/-- Numbered old clauses after replacing the selected two slots. -/
def spliceOldClauses (n : ℕ) (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  clauses.mapIdx (spliceClause n first second)

/-- Attach the old two variables at ports `0,1` and shift the fixed
fifteen auxiliary variables to indices `n,...,n+14`. -/
def crossoverVariable (n x y index : ℕ) : ℕ :=
  if index = 0 then x
  else if index = 1 then y
  else n + (index - 2)

def crossoverClause (n x y : ℕ)
    (clause : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (crossoverVariable n x y clause.1,
   crossoverVariable n x y clause.2.1,
   crossoverVariable n x y clause.2.2)

def fixedCrossoverClauses : List (ℕ × ℕ × ℕ) :=
  oneInThreeCrossoverFormula.clauses.map OneInThreeWordProgram.rawClause

def crossoverClauses (n x y : ℕ) : List (ℕ × ℕ × ℕ) :=
  fixedCrossoverClauses.map (crossoverClause n x y)

/-- Total raw clause operation, with the two old variables supplied
separately from the occurrence-site lookup. -/
def spliceClauses (n : ℕ) (first second : ℕ × ℕ)
    (x y : ℕ) (clauses : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ) :=
  spliceOldClauses n first second clauses ++
    crossoverClauses n x y

/-- Raw numeric site of a typed occurrence. -/
def rawSite {formula : PositiveOneInThreeCNF}
    (site : formula.OccurrenceSite) : ℕ × ℕ :=
  (site.1.val, site.2.val)

theorem rawEntry_typed {n : ℕ}
    (clause : Fin n × Fin n × Fin n) (slot : Fin 3) :
    rawEntry (OneInThreeWordProgram.rawClause clause) slot.val =
      (clauseEntry clause slot).val := by
  fin_cases slot <;> simp [rawEntry, clauseEntry,
    OneInThreeWordProgram.rawClause]

theorem spliceEntry_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (row : Fin formula.clauses.length) (slot : Fin 3) :
    (crossoverSpliceEntry formula first second row slot).val =
      spliceEntry formula.varCount (rawSite first) (rawSite second)
        row.val slot.val
        (clauseEntry (formula.clauses.get row) slot).val := by
  rcases first with ⟨firstRow, firstSlot⟩
  rcases second with ⟨secondRow, secondSlot⟩
  simp [crossoverSpliceEntry, spliceEntry, rawSite,
    Prod.mk.injEq, Fin.ext_iff]
  split_ifs <;> simp

/-- The numeric old-clause transformation is the proof-erasure of
the typed splice, in row order and with repeated occurrences intact. -/
theorem spliceOldClauses_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    spliceOldClauses formula.varCount
        (rawSite first) (rawSite second)
        (formula.clauses.map OneInThreeWordProgram.rawClause) =
      (formula.crossoverSpliceClauses first second).map
        OneInThreeWordProgram.rawClause := by
  simp only [spliceOldClauses, crossoverSpliceClauses,
    List.mapIdx_eq_ofFn, List.map_ofFn, List.length_map]
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  apply congrArg List.ofFn
  funext row
  apply Prod.ext
  · exact (spliceEntry_typed formula first second row 0).symm
  · apply Prod.ext
    · exact (spliceEntry_typed formula first second row 1).symm
    · exact (spliceEntry_typed formula first second row 2).symm

theorem crossoverVariable_typed {n : ℕ}
    (x y : Fin n) (index : Fin 17) :
    (crossoverVariableMap x y index).val =
      crossoverVariable n x.val y.val index.val := by
  fin_cases index <;> simp [crossoverVariableMap, crossoverVariable]

theorem crossoverClauses_typed {n : ℕ} (x y : Fin n) :
    crossoverClauses n x.val y.val =
      (PositiveOneInThreeCNF.crossoverClauses x y).map
        OneInThreeWordProgram.rawClause := by
  change List.map (crossoverClause n x.val y.val ∘
      OneInThreeWordProgram.rawClause)
        oneInThreeCrossoverFormula.clauses =
    List.map (OneInThreeWordProgram.rawClause ∘
      mapClause (crossoverVariableMap x y))
        oneInThreeCrossoverFormula.clauses
  apply List.map_congr_left
  intro clause _
  exact Prod.ext (crossoverVariable_typed x y clause.1).symm
    (Prod.ext (crossoverVariable_typed x y clause.2.1).symm
      (crossoverVariable_typed x y clause.2.2).symm)

theorem spliceClauses_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    spliceClauses formula.varCount (rawSite first) (rawSite second)
      (formula.occurrenceVariable first).val
      (formula.occurrenceVariable second).val
      (formula.clauses.map OneInThreeWordProgram.rawClause) =
    (formula.spliceCrossover first second).clauses.map
      OneInThreeWordProgram.rawClause := by
  simp only [spliceClauses, PositiveOneInThreeCNF.spliceCrossover,
    List.map_append]
  rw [spliceOldClauses_typed, crossoverClauses_typed]

/-- Any physical writer computing the raw numeric clause operation
and printing it with the new unary width produces this exact word. -/
theorem splice_word_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    OneInThreeWordProgram.word.run
      (formula.varCount + 15,
        spliceClauses formula.varCount (rawSite first) (rawSite second)
          (formula.occurrenceVariable first).val
          (formula.occurrenceVariable second).val
          (formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.spliceCrossover first second).encode := by
  rw [spliceClauses_typed]
  simpa only [PositiveOneInThreeCNF.spliceCrossover] using
    OneInThreeWordProgram.word_typed
      (formula.spliceCrossover first second)

end Undec.Core.Holant.Problem.OneInThreeSpliceRaw
