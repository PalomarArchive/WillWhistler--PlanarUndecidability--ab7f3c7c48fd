module

public import Undec.Core.Holant.Problem.PlanarPottsFramedThreeGuardRoute
public import Undec.Core.Holant.Problem.PlanarPottsFacePortTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsThreeFaceGuardWordProgram

/-!
# Costed public writer for two anchor joins and three guards

The packet carries five numeric corner pairs and the original map
tables. Two source-paid face-port table updates feed the checked
three-edge writer, which emits the exact official public query.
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
local notation "AnchorSites" => prodBitEncoding Sites Sites
local notation "GuardSites" => prodBitEncoding Sites (prodBitEncoding Sites Sites)
local notation "AllSites" => prodBitEncoding AnchorSites GuardSites
local notation "Source" => prodBitEncoding AllSites Rows

private abbrev SitePacket :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
    ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
private abbrev Packet := SitePacket × (List ℕ × List ℕ)

private noncomputable def sitesField :
    Program Packet SitePacket Source AllSites :=
  projectFirst AllSites Rows

private noncomputable def tablesField :
    Program Packet (List ℕ × List ℕ) Source Rows :=
  projectSecond AllSites Rows

private noncomputable def anchorSitesField :
    Program Packet ((ℕ × ℕ) × (ℕ × ℕ)) Source AnchorSites :=
  (projectFirst AnchorSites GuardSites).comp sitesField

private noncomputable def guardSitesField :
    Program Packet ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
      Source GuardSites :=
  (projectSecond AnchorSites GuardSites).comp sitesField

private noncomputable def falseSitesField :
    Program Packet (ℕ × ℕ) Source Sites :=
  (projectFirst Sites Sites).comp anchorSitesField

private noncomputable def referenceSitesField :
    Program Packet (ℕ × ℕ) Source Sites :=
  (projectSecond Sites Sites).comp anchorSitesField

private noncomputable def afterFalseTables :
    Program Packet (List ℕ × List ℕ) Source Rows :=
  joinFacePortTables.comp (falseSitesField.fanout tablesField)

private noncomputable def afterReferenceTables :
    Program Packet (List ℕ × List ℕ) Source Rows :=
  joinFacePortTables.comp
    (referenceSitesField.fanout afterFalseTables)

/-- A standard polynomial-time TM2 whose input pays for every site
index and both original map tables. -/
@[no_expose]
noncomputable def framedThreeGuardWord :
    Program _ (List Undec.Core.Holant.Statement.Alphabet)
      Source alphabetWordBitEncoding :=
  threeFaceGuardWord.comp
    (guardSitesField.fanout afterReferenceTables)

/-- On certified five-stage geometry, the physical writer emits the
exact statement-alphabet word of the final planar map. -/
theorem framedThreeGuardWord_correct
    {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) :
    framedThreeGuardWord.run
      ((((route.anchors.falseJoin.hostPort.val,
          route.anchors.falseJoin.cellPort.val),
        (route.anchors.referenceJoin.hostPort.val,
          route.anchors.referenceJoin.cellPort.val)),
        ((route.guards.first.reference.val,
            route.guards.first.signal.val),
          ((route.guards.second.reference.val,
              route.guards.second.signal.val),
            (route.guards.third.reference.val,
              route.guards.third.signal.val)))),
        numericPottsTables input) =
      encodePlanarPottsInput route.output := by
  change threeFaceGuardWord.run
    (((route.guards.first.reference.val,
        route.guards.first.signal.val),
      ((route.guards.second.reference.val,
          route.guards.second.signal.val),
        (route.guards.third.reference.val,
          route.guards.third.signal.val))),
      joinFacePortTables.run
        ((route.anchors.referenceJoin.hostPort.val,
          route.anchors.referenceJoin.cellPort.val),
          joinFacePortTables.run
            ((route.anchors.falseJoin.hostPort.val,
              route.anchors.falseJoin.cellPort.val),
              numericPottsTables input))) = _
  rw [joinFacePortTables_correct input
    route.anchors.falseJoin.hostPort
    route.anchors.falseJoin.cellPort
    route.anchors.falseJoin.separate
    route.anchors.falseJoin.sameFace]
  change threeFaceGuardWord.run
    (((route.guards.first.reference.val,
        route.guards.first.signal.val),
      ((route.guards.second.reference.val,
          route.guards.second.signal.val),
        (route.guards.third.reference.val,
          route.guards.third.signal.val))),
      joinFacePortTables.run
        ((route.anchors.referenceJoin.hostPort.val,
          route.anchors.referenceJoin.cellPort.val),
          numericPottsTables route.anchors.falseJoin.output)) = _
  rw [joinFacePortTables_correct route.anchors.falseJoin.output
    route.anchors.referenceJoin.hostPort
    route.anchors.referenceJoin.cellPort
    route.anchors.referenceJoin.separate
    route.anchors.referenceJoin.sameFace]
  change threeFaceGuardWord.run
    (((route.guards.first.reference.val,
        route.guards.first.signal.val),
      ((route.guards.second.reference.val,
          route.guards.second.signal.val),
        (route.guards.third.reference.val,
          route.guards.third.signal.val))),
      numericPottsTables route.anchors.output) = _
  exact threeFaceGuardWord_correct route.guards

end Undec.Core.Holant.Problem.Potts
