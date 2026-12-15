module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesNumericSchedule
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Physical schedule for the all-edge Potts series writer

The source pairing row physically pays for its enumeration. Its
smaller-dart entries are filtered in numeric order. The source rotation
row pays for `n+1` unary markers, used to repeat each representative.
Every component is a standard-TM2 structured program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding

private theorem enumeratePairing_eq_lookup (pairing : List ℕ) :
    pairing.mapIdx (fun index partner => (index, partner)) =
      (List.range pairing.length).map
        (fun index => (index, pairing[index]?.getD 0)) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_mapIdx, List.getElem_map,
      List.getElem_range]
    have hpair : index < pairing.length := by simpa using hleft
    simp [List.getElem?_eq_getElem hpair]

private theorem filterPairMapFirst
    (indices : List ℕ) (lookup : ℕ → ℕ) :
    (((indices.map fun index => (index, lookup index)).filter
      (fun entry => decide (entry.1 < entry.2))).map Prod.fst) =
      indices.filter (fun index => decide (index < lookup index)) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      by_cases h : index < lookup index <;> simp [h, ih]

/-- Standard-TM2 ascending scan of numeric smaller-dart sites. -/
noncomputable def seriesRepresentativesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Rows NL :=
  (mapFramedList (projectFirst N N)).comp
    ((filterFramedList lessThan).comp
      ((enumerateFramedList N).comp (projectSecond NL NL)))

@[simp] theorem seriesRepresentativesProgram_run
    (rotation pairing : List ℕ) :
    seriesRepresentativesProgram.run (rotation, pairing) =
      numericSeriesRepresentatives pairing := by
  simp only [seriesRepresentativesProgram, Program.comp_run,
    mapFramedList_run, filterFramedList_run,
    enumerateFramedList_run, projectSecond_run]
  rw [enumeratePairing_eq_lookup]
  exact filterPairMapFirst (List.range pairing.length)
    (fun index => pairing[index]?.getD 0)

local notation "sourceSeriesCountUnary" =>
  Program.comp successorUnary
    (Program.comp (framedListLengthUnary N) (projectFirst NL NL))

@[simp] theorem sourceSeriesCountUnary_run
    (rotation pairing : List ℕ) :
    (sourceSeriesCountUnary).run (rotation, pairing) =
      rotation.length + 1 := rfl

/-- Source-paid standard-TM2 program producing the complete numeric
site list in the same grouped order as the certified plane writer. -/
noncomputable def seriesSitesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Rows NL :=
  let count := projectFirst U N
  let site := projectSecond U N
  let singleton := (singletonFramedList N).comp site
  let repeatOneSite := (repeatFramedListByUnary N).comp (singleton.fanout count)
  (flattenFramedList N).comp
    ((retainedWordRow repeatOneSite).comp
      (Program.fanout sourceSeriesCountUnary seriesRepresentativesProgram))

@[simp] theorem seriesSitesProgram_run
    (rotation pairing : List ℕ) :
    seriesSitesProgram.run (rotation, pairing) =
      numericSeriesSites pairing (rotation.length + 1) := by
  simp [seriesSitesProgram, numericSeriesSites, List.flatMap]

end Undec.Core.Holant.Problem.Potts
