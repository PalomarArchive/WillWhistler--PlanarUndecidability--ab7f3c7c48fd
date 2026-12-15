module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerWordProgram
public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverJoinFirstSplice

/-!
# Numeric vertex joins for the physical crossover splice

The existing raw two-table updater covered distinct corners. A
transfer can detach a singleton occurrence whose predecessor is the
occurrence itself, so the numeric correctness law must also cover a
repeated corner. The same source-paid updater works in both cases.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "Rows" => prodBitEncoding Row Row
local notation "Sites" => prodBitEncoding N (prodBitEncoding N N)
local notation "Input" => prodBitEncoding Sites Rows

/-- The physical source-paid table swap matches a vertex-corner
join even when both selected darts coincide. -/
theorem joinVertexNumericTables_raw_any
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    joinVertexNumericTables first.val second.val
        (rawPottsTables code) =
      rawPottsTables (code.joinVertexCorners first second) := by
  by_cases hdistinct : first ≠ second
  · exact joinVertexNumericTables_raw code hwell first second hdistinct
  · have heq : first = second := Classical.not_not.mp hdistinct
    subst second
    apply Prod.ext
    · simp only [joinVertexNumericTables, rawPottsTables,
        MapCode.joinVertexCorners]
      apply List.ext_getElem
      · simp
      · intro index hleft hright
        simp only [List.getElem_set, List.getElem_ofFn]
        split_ifs with hindex
        · subst index
          simp [Equiv.swap_self]
        · simp [Equiv.swap_self]
    · rfl

/-- Two numeric swaps implement detachment followed by reattachment,
including a singleton selected vertex. -/
def transferNumericTables (predecessor selected target : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  joinVertexNumericTables selected target
    (joinVertexNumericTables predecessor selected tables)

theorem transferNumericTables_raw
    (code : MapCode) (hwell : code.WellFormed)
    (predecessor selected target : Fin code.dartCount) :
    transferNumericTables predecessor.val selected.val target.val
      (rawPottsTables code) =
      rawPottsTables
        (code.transferVertexDart predecessor selected target) := by
  unfold transferNumericTables MapCode.transferVertexDart
  rw [joinVertexNumericTables_raw_any code hwell
    predecessor selected]
  exact joinVertexNumericTables_raw_any
    (code.detachVertexDart predecessor selected)
    (code.detachVertexDart_wellFormed hwell predecessor selected)
    selected target

private noncomputable def predecessorField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N (prodBitEncoding N N)).comp
    (projectFirst Sites Rows)

private noncomputable def selectedField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  ((projectFirst N N).comp
    (projectSecond N (prodBitEncoding N N))).comp
      (projectFirst Sites Rows)

private noncomputable def targetField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  ((projectSecond N N).comp
    (projectSecond N (prodBitEncoding N N))).comp
      (projectFirst Sites Rows)

private noncomputable def tablesField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  projectSecond Sites Rows

private noncomputable def detachedTables :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((predecessorField.fanout selectedField).fanout tablesField)

/-- Literal standard-TM2 transfer updater on framed numeric map
tables and three supplied dart numbers. -/
@[no_expose] noncomputable def transferTables :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((selectedField.fanout targetField).fanout detachedTables)

@[simp] theorem transferTables_run
    (predecessor selected target : ℕ)
    (tables : List ℕ × List ℕ) :
    transferTables.run
        ((predecessor, (selected, target)), tables) =
      transferNumericTables predecessor selected target tables := by
  rfl

end Undec.Core.Holant.Problem.Potts
