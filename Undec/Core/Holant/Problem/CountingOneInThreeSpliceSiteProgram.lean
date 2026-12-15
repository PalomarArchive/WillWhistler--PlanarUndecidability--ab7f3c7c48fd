module

public import Undec.Core.Holant.Problem.CountingOneInThreeSpliceOldRowsProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder

/-!
# Physical lookup of two selected one-in-three occurrences

The source carries a public-unary variable width, two binary numeric
sites, and a canonical framed clause table. A standard TM2 selects
each row and then one of its three occurrence slots. Out-of-range
rows use the explicit default triple; valid typed sites recover their
exact original variable indices.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreeSpliceSiteProgram

open Undec.Core.Holant.Complexity.Structured
open OneInThreeSpliceRaw

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "Site" => prodBitEncoding N N
local notation "Sites" => prodBitEncoding Site Site
local notation "Triple" => prodBitEncoding N Site
local notation "Rows" => listBitEncoding Triple
local notation "Source" => prodBitEncoding U (prodBitEncoding Sites Rows)

/-- Select one slot from a numeric triple, with the third slot also
serving as the total fallback for invalid slot indices. -/
noncomputable def entry :
    Program ((ℕ × ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding Triple N) N := by
  let triple := projectFirst Triple N
  let slot := projectSecond Triple N
  let first := (projectFirst N Site).comp triple
  let rest := (projectSecond N Site).comp triple
  let second := (projectFirst N N).comp rest
  let third := (projectSecond N N).comp rest
  let isSlot (fixed : ℕ) :=
    equal.comp (slot.fanout
      (constant (prodBitEncoding Triple N) N fixed))
  exact (selectByBool N).comp
    ((isSlot 0).fanout
      (first.fanout
        ((selectByBool N).comp
          ((isSlot 1).fanout (second.fanout third)))))

@[simp] theorem entry_run
    (clause : ℕ × ℕ × ℕ) (slot : ℕ) :
    entry.run (clause, slot) = rawEntry clause slot := by
  rcases clause with ⟨a, b, c⟩
  simp [entry, rawEntry]

private noncomputable def sourceFields :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ))
      Source (prodBitEncoding Sites Rows) :=
  projectSecond U (prodBitEncoding Sites Rows)

private noncomputable def sitesField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      ((ℕ × ℕ) × (ℕ × ℕ)) Source Sites :=
  (projectFirst Sites Rows).comp sourceFields

private noncomputable def rowsField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  (projectSecond Sites Rows).comp sourceFields

private noncomputable def firstSite :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site :=
  (projectFirst Site Site).comp sitesField

private noncomputable def secondSite :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site :=
  (projectSecond Site Site).comp sitesField

private noncomputable def atSite
    (site : Program
      (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
        List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site) :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N := by
  let row := (projectFirst N N).comp site
  let slot := (projectSecond N N).comp site
  let selected := (selectFramedListGetD Triple (0, 0, 0)).comp
    (row.fanout rowsField)
  exact entry.comp (selected.fanout slot)

/-- First selected original variable, obtained by physical row and
slot lookup. -/
@[no_expose] noncomputable def firstVariable :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N :=
  atSite firstSite

/-- Second selected original variable. -/
@[no_expose] noncomputable def secondVariable :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N :=
  atSite secondSite

@[simp] theorem firstVariable_run
    (n : ℕ) (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    firstVariable.run (n, ((first, second), clauses)) =
      rawEntry (clauses[first.1]?.getD (0, 0, 0)) first.2 := by
  simp [firstVariable, atSite, firstSite, sitesField,
    sourceFields, rowsField]

@[simp] theorem secondVariable_run
    (n : ℕ) (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    secondVariable.run (n, ((first, second), clauses)) =
      rawEntry (clauses[second.1]?.getD (0, 0, 0)) second.2 := by
  simp [secondVariable, atSite, secondSite, sitesField,
    sourceFields, rowsField]

theorem firstVariable_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    firstVariable.run
      (formula.varCount,
        ((rawSite first, rawSite second),
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.occurrenceVariable first).val := by
  rw [firstVariable_run]
  simp [rawSite, List.get_eq_getElem,
    rawEntry_typed, PositiveOneInThreeCNF.occurrenceVariable]

theorem secondVariable_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    secondVariable.run
      (formula.varCount,
        ((rawSite first, rawSite second),
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.occurrenceVariable second).val := by
  rw [secondVariable_run]
  simp [rawSite, List.get_eq_getElem,
    rawEntry_typed, PositiveOneInThreeCNF.occurrenceVariable]

end Undec.Core.Holant.Problem.OneInThreeSpliceSiteProgram
