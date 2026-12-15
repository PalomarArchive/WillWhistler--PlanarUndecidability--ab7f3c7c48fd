module

public import Undec.Core.Holant.Problem.PlanarPottsFramedThreeGuardWordProgram

/-!
# Source-paid tables for one complete framed guard correction

The five actual join operations are compiled as a standard-TM2 table
transformer. Unlike the existing public-word printer, it retains the
two numeric rows so successive corrected cells can be compiled without
decoding intermediate official words. The input explicitly pays for
all ten port indices and the current rotation/pairing tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "GuardSites" => prodBitEncoding Sites (prodBitEncoding Sites Sites)
local notation "AnchorSites" => prodBitEncoding Sites Sites
local notation "AllSites" => prodBitEncoding AnchorSites GuardSites
local notation "Input" => prodBitEncoding AllSites Rows

/-- The physical site packet, in two anchor-pair then three guard-pair
order. Guard-pair numbers refer to the successive enlarged maps. -/
abbrev FramedGuardSitePacket :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
    ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))

def framedGuardSites {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) : FramedGuardSitePacket :=
  (((route.anchors.falseJoin.hostPort.val,
      route.anchors.falseJoin.cellPort.val),
    (route.anchors.referenceJoin.hostPort.val,
      route.anchors.referenceJoin.cellPort.val)),
    ((route.guards.first.reference.val,
        route.guards.first.signal.val),
      ((route.guards.second.reference.val,
          route.guards.second.signal.val),
        (route.guards.third.reference.val,
          route.guards.third.signal.val))))

/-- One source-paid standard-TM2 step that retains both map tables. -/
noncomputable def framedThreeGuardTables :
    Program (FramedGuardSitePacket × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows := by
  let sitesField := projectFirst AllSites Rows
  let tablesField := projectSecond AllSites Rows
  let anchorsField := (projectFirst AnchorSites GuardSites).comp sitesField
  let guardsField := (projectSecond AnchorSites GuardSites).comp sitesField
  let falseSites := (projectFirst Sites Sites).comp anchorsField
  let referenceSites := (projectSecond Sites Sites).comp anchorsField
  let firstGuardSites := (projectFirst Sites (prodBitEncoding Sites Sites)).comp guardsField
  let lastGuardSites := (projectSecond Sites (prodBitEncoding Sites Sites)).comp guardsField
  let secondGuardSites := (projectFirst Sites Sites).comp lastGuardSites
  let thirdGuardSites := (projectSecond Sites Sites).comp lastGuardSites
  let afterFalse := joinFacePortTables.comp
    (falseSites.fanout tablesField)
  let afterReference := joinFacePortTables.comp
    (referenceSites.fanout afterFalse)
  let afterFirstGuard := twoCornerTables.comp
    (firstGuardSites.fanout afterReference)
  let afterSecondGuard := twoCornerTables.comp
    (secondGuardSites.fanout afterFirstGuard)
  exact twoCornerTables.comp
    (thirdGuardSites.fanout afterSecondGuard)

theorem framedThreeGuardTables_correct
    {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) :
    framedThreeGuardTables.run
        (framedGuardSites route, numericPottsTables input) =
      numericPottsTables route.output := by
  change twoCornerTables.run
    ((route.guards.third.reference.val,
        route.guards.third.signal.val),
      twoCornerTables.run
        ((route.guards.second.reference.val,
            route.guards.second.signal.val),
          twoCornerTables.run
            ((route.guards.first.reference.val,
                route.guards.first.signal.val),
              joinFacePortTables.run
                ((route.anchors.referenceJoin.hostPort.val,
                    route.anchors.referenceJoin.cellPort.val),
                  joinFacePortTables.run
                    ((route.anchors.falseJoin.hostPort.val,
                        route.anchors.falseJoin.cellPort.val),
                      numericPottsTables input))))) = _
  rw [joinFacePortTables_correct input
    route.anchors.falseJoin.hostPort
    route.anchors.falseJoin.cellPort
    route.anchors.falseJoin.separate
    route.anchors.falseJoin.sameFace]
  change twoCornerTables.run
    ((route.guards.third.reference.val,
        route.guards.third.signal.val),
      twoCornerTables.run
        ((route.guards.second.reference.val,
            route.guards.second.signal.val),
          twoCornerTables.run
            ((route.guards.first.reference.val,
                route.guards.first.signal.val),
              joinFacePortTables.run
                ((route.anchors.referenceJoin.hostPort.val,
                    route.anchors.referenceJoin.cellPort.val),
                  numericPottsTables route.anchors.falseJoin.output)))) = _
  rw [joinFacePortTables_correct route.anchors.falseJoin.output
    route.anchors.referenceJoin.hostPort
    route.anchors.referenceJoin.cellPort
    route.anchors.referenceJoin.separate
    route.anchors.referenceJoin.sameFace]
  change twoCornerTables.run
    ((route.guards.third.reference.val,
        route.guards.third.signal.val),
      twoCornerTables.run
        ((route.guards.second.reference.val,
            route.guards.second.signal.val),
          twoCornerTables.run
            ((route.guards.first.reference.val,
                route.guards.first.signal.val),
              numericPottsTables route.anchors.output))) = _
  simp only [twoCornerTables_run]
  rw [twoCornerNumericTables_correct route.anchors.output
    route.guards.first.reference route.guards.first.signal
    route.guards.first.distinct route.guards.first.sameFace]
  change twoCornerNumericTables
    route.guards.third.reference.val route.guards.third.signal.val
      (twoCornerNumericTables
        route.guards.second.reference.val route.guards.second.signal.val
        (numericPottsTables route.guards.first.output)) = _
  rw [twoCornerNumericTables_correct route.guards.first.output
    route.guards.second.reference route.guards.second.signal
    route.guards.second.distinct route.guards.second.sameFace]
  change twoCornerNumericTables
    route.guards.third.reference.val route.guards.third.signal.val
      (numericPottsTables route.guards.second.output) = _
  exact twoCornerNumericTables_correct route.guards.second.output
    route.guards.third.reference route.guards.third.signal
    route.guards.third.distinct route.guards.third.sameFace

end Undec.Core.Holant.Problem.Potts
