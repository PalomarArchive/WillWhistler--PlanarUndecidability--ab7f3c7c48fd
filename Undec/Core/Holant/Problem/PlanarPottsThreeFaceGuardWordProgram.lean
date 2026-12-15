module

public import Undec.Core.Holant.Problem.PlanarPottsThreeFaceGuardRoute
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerWordProgram

/-!
# Physical public writer for three certified face guards

The source packet contains three numeric pairs of old dart corners
and the initial rotation/pairing tables. Three standard-TM2 table
updates are composed directly, then the final fields are serialized
as the exact official planar-Potts word. The same-face certificates
are proof resources for correctness; they do not occupy source bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "ThreeSites" => prodBitEncoding Sites (prodBitEncoding Sites Sites)
local notation "Source" => prodBitEncoding ThreeSites Rows

private noncomputable def sitesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ))
      ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) Source ThreeSites :=
  projectFirst ThreeSites Rows

private noncomputable def tablesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source Rows :=
  projectSecond ThreeSites Rows

private noncomputable def firstSitesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (ℕ × ℕ) Source Sites :=
  (projectFirst Sites (prodBitEncoding Sites Sites)).comp sitesField

private noncomputable def lastSitesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) ((ℕ × ℕ) × (ℕ × ℕ)) Source
      (prodBitEncoding Sites Sites) :=
  (projectSecond Sites (prodBitEncoding Sites Sites)).comp sitesField

private noncomputable def secondSitesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (ℕ × ℕ) Source Sites :=
  (projectFirst Sites Sites).comp lastSitesField

private noncomputable def thirdSitesField :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (ℕ × ℕ) Source Sites :=
  (projectSecond Sites Sites).comp lastSitesField

private noncomputable def firstTables :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (List ℕ × List ℕ) Source Rows :=
  twoCornerTables.comp (firstSitesField.fanout tablesField)

private noncomputable def secondTables :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (List ℕ × List ℕ) Source Rows :=
  twoCornerTables.comp (secondSitesField.fanout firstTables)

private noncomputable def thirdFields :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ)) (ℕ × List ℕ) Source
      (prodBitEncoding N NL) :=
  twoCornerFields.comp (thirdSitesField.fanout secondTables)

/-- A standard-TM2 program for the final official public word. The
three numeric corner pairs, as well as the initial tables, are paid
for by the source encoding. -/
@[no_expose]
noncomputable def threeFaceGuardWord :
    Program (((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (List ℕ × List ℕ))
      (List Undec.Core.Holant.Statement.Alphabet) Source
      alphabetWordBitEncoding :=
  publicFieldsWord.comp thirdFields

/-- Exact public output for any three-stage certified guard route. -/
theorem threeFaceGuardWord_correct
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input) :
    threeFaceGuardWord.run
        (((route.first.reference.val, route.first.signal.val),
          ((route.second.reference.val, route.second.signal.val),
            (route.third.reference.val, route.third.signal.val))),
          numericPottsTables input) =
      encodePlanarPottsInput route.output := by
  change publicFieldsWord.run
    (twoCornerFields.run
      ((route.third.reference.val, route.third.signal.val),
        twoCornerTables.run
          ((route.second.reference.val, route.second.signal.val),
            twoCornerTables.run
              ((route.first.reference.val, route.first.signal.val),
                numericPottsTables input)))) = _
  rw [twoCornerTables_run route.first.reference.val
    route.first.signal.val]
  rw [twoCornerNumericTables_correct input
    route.first.reference route.first.signal
    route.first.distinct route.first.sameFace]
  change publicFieldsWord.run
    (twoCornerFields.run
      ((route.third.reference.val, route.third.signal.val),
        twoCornerTables.run
          ((route.second.reference.val, route.second.signal.val),
            numericPottsTables route.first.output))) = _
  rw [twoCornerTables_run route.second.reference.val
    route.second.signal.val]
  rw [twoCornerNumericTables_correct route.first.output
    route.second.reference route.second.signal
    route.second.distinct route.second.sameFace]
  change publicFieldsWord.run
    (twoCornerFields.run
      ((route.third.reference.val, route.third.signal.val),
        numericPottsTables route.second.output)) = _
  rw [twoCornerFields_correct route.second.output
    route.third.reference route.third.signal
    route.third.distinct route.third.sameFace]
  exact publicFieldsWord_input route.output

end Undec.Core.Holant.Problem.Potts
