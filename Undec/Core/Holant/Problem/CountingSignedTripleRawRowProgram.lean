module

public import Undec.Core.Holant.Problem.CountingSignedTriplePositiveNumeric
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Costed extraction of ordered signed triples

The source parser supplies canonically framed raw literal rows. This
program physically selects their first three occurrences. It is total on
arbitrary rows; agreement with the signed-triple view is asserted only
for the exact-width source class.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SignedTripleRawRowProgram

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open SignedTriplePositiveNumeric

local notation "LiteralEncoding" => (prodBitEncoding natBitEncoding boolBitEncoding)
local notation "RowEncoding" => listBitEncoding LiteralEncoding
local notation "TripleEncoding" =>
  (prodBitEncoding LiteralEncoding (prodBitEncoding LiteralEncoding LiteralEncoding))

def rawTriple (row : List RawLiteral) : RawTriple :=
  (row[0]?.getD (0, false),
    row[1]?.getD (0, false),
    row[2]?.getD (0, false))

noncomputable def field (offset : ℕ) :
    Program (List RawLiteral) RawLiteral
      RowEncoding LiteralEncoding :=
  (selectFramedListGetD LiteralEncoding (0, false)).comp
    ((constant RowEncoding natBitEncoding offset).fanout
      (Program.identity RowEncoding))

@[simp] theorem field_run (offset : ℕ)
    (row : List RawLiteral) :
    (field offset).run row = row[offset]?.getD (0, false) := rfl

noncomputable def triple :
    Program (List RawLiteral) RawTriple
      RowEncoding TripleEncoding :=
  (field 0).fanout ((field 1).fanout (field 2))

@[simp] theorem triple_run (row : List RawLiteral) :
    triple.run row = rawTriple row := rfl

noncomputable def rows :
    Program (List (List RawLiteral)) (List RawTriple)
      (listBitEncoding RowEncoding)
      (listBitEncoding TripleEncoding) :=
  mapFramedList triple

@[simp] theorem rows_run (source : List (List RawLiteral)) :
    rows.run source = source.map rawTriple := by
  simp [rows, rawTriple]

theorem rawTriple_exact (a b c : RawLiteral) :
    rawTriple [a, b, c] = (a, b, c) := rfl

theorem triple_typed (formula : ThreeCNF.ExactThreeCNF)
    (index : Fin formula.formula.clauses.length) :
    triple.run
      ((formula.formula.clauses.get index).map ThreeCNF.rawLiteral) =
        eraseTriple (formula.clauseTriple index) := by
  rw [triple_run, formula.clauseTriple_eq_list index]
  rfl

theorem rows_typed (formula : ThreeCNF.ExactThreeCNF) :
    rows.run (formula.formula.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
      formula.signedTripleView.clauses.map eraseTriple := by
  rw [rows_run]
  simp only [ThreeCNF.ExactThreeCNF.signedTripleView,
    List.map_ofFn, List.map_map]
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext index
  exact triple_typed formula index

end Undec.Core.Holant.Problem.SignedTripleRawRowProgram
