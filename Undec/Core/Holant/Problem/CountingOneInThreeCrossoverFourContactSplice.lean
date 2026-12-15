module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverPlaneMap
public import Undec.Core.Holant.Source.MapVertexDartTransfer
public import Undec.Core.Holant.Source.MapVertexCornerJoinPlanarTrace
public import Undec.Core.Holant.Source.MapDisjointSumComponents

/-!
# Four-contact map splice for one-in-three crossover

The fixed crossover is a **closed** 72-dart incidence graph with four
degree-two variable contacts. A formula splice retains all old edges:
it moves two selected old occurrence darts to the gadget's new-variable
contacts `x'`,`y'`, and merges the gadget's `x`,`y` contact rotations
with the old variables. Edge pairing never changes.

This file states the actual map operation. Its planarity theorem has
local corridor certificates for the three attachments after the first
cross-component attachment. A strip embedding can supply those
certificates; arbitrary host planarity alone cannot.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem disjointSum_isPlanar
    (left right : MapCode)
    (hleft : left.IsPlanar) (hright : right.IsPlanar) :
    (left.disjointSum right).IsPlanar := by
  have hsum : (left.disjointSum right).WellFormed :=
    left.disjointSum_wellFormed right hleft.1 hright.1
  apply ((left.disjointSum right).isPlanar_iff_componentEulerMeasure_eq_zero hsum).mpr
  have hl := (left.isPlanar_iff_componentEulerMeasure_eq_zero hleft.1).mp hleft
  have hr := (right.isPlanar_iff_componentEulerMeasure_eq_zero hright.1).mp hright
  unfold MapCode.componentEulerMeasure at hl hr ⊢
  rw [left.disjointSum_componentCount right hleft.1 hright.1,
    left.disjointSum_eulerCharacteristic right hleft.1 hright.1]
  omega

private theorem crossover_isPlanar :
    oneInThreeCrossoverIncidenceCode.IsPlanar := by
  have hplane := oneInThreeCrossoverIncidenceCode_isPlane
  apply (oneInThreeCrossoverIncidenceCode.isPlanar_iff_componentEulerMeasure_eq_zero
    hplane.1).mpr
  unfold MapCode.componentEulerMeasure
  rw [oneInThreeCrossoverIncidenceCode.componentCount_eq_one_of_connected
    hplane.2.2.1 hplane.2.1, hplane.2.2.2]
  norm_num

/-- Numbered old-variable and old-clause occurrence sites. The two
occurrence darts will move to the fixed crossover's `x'`,`y'` vertex
cycles; the two old-variable darts will merge with its `x`,`y` cycles. -/
structure CrossoverFourContactSites (host : MapCode) where
  oldX : Fin host.dartCount
  oldY : Fin host.dartCount
  occurrenceX : Fin host.dartCount
  occurrenceY : Fin host.dartCount
  predecessorX : Fin host.dartCount
  predecessorY : Fin host.dartCount

namespace CrossoverFourContactSites

variable {host : MapCode} (sites : CrossoverFourContactSites host)

/-- The old host occupies the first dart interval. -/
def oldDart (_sites : CrossoverFourContactSites host)
    (dart : Fin host.dartCount) :
    Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inl dart)

/-- Fixed crossover contact darts, numbered in the second interval. -/
def cellDart (_sites : CrossoverFourContactSites host)
    (dart : Fin 72) :
    Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inr dart)

def before (_sites : CrossoverFourContactSites host) : MapCode :=
  host.disjointSum oneInThreeCrossoverIncidenceCode

/-- Move the selected first old clause occurrence to contact `x'`. -/
def afterFirstOccurrence (sites : CrossoverFourContactSites host) : MapCode :=
  sites.before.transferVertexDart
    (sites.oldDart sites.predecessorX)
    (sites.oldDart sites.occurrenceX)
    (sites.cellDart 25)

/-- Move the second old clause occurrence to contact `y'`. -/
def afterSecondOccurrence (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterFirstOccurrence.transferVertexDart
    (sites.oldDart sites.predecessorY)
    (sites.oldDart sites.occurrenceY)
    (sites.cellDart 43)

/-- Identify gadget contact `x` with the old `x` variable. -/
def afterOldX (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterSecondOccurrence.joinVertexCorners
    (sites.oldDart sites.oldX) (sites.cellDart 1)

/-- The literal four-contact map splice. -/
def splice (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterOldX.joinVertexCorners
    (sites.oldDart sites.oldY) (sites.cellDart 7)

@[simp] theorem splice_dartCount :
    sites.splice.dartCount = host.dartCount + 72 := rfl

/-- All old and gadget edges survive literally: the splice changes
only the vertex rotation table. -/
theorem splice_pairing
    (dart : Fin (host.dartCount + 72)) :
    sites.splice.pairing dart = sites.before.pairing dart := rfl

theorem splice_pairing_old (dart : Fin host.dartCount) :
    sites.splice.pairing (sites.oldDart dart) =
      sites.oldDart (host.pairing dart) := by
  rw [sites.splice_pairing]
  exact host.disjointSum_pairing_left oneInThreeCrossoverIncidenceCode dart

theorem splice_pairing_cell (dart : Fin 72) :
    sites.splice.pairing (sites.cellDart dart) =
      sites.cellDart (oneInThreeCrossoverIncidenceCode.pairing dart) := by
  rw [sites.splice_pairing]
  exact host.disjointSum_pairing_right oneInThreeCrossoverIncidenceCode dart

theorem splice_wellFormed (hhost : host.WellFormed) :
    sites.splice.WellFormed := by
  have hzero : sites.before.WellFormed :=
    host.disjointSum_wellFormed oneInThreeCrossoverIncidenceCode
      hhost oneInThreeCrossoverIncidenceCode_wellFormed
  have hfirst : sites.afterFirstOccurrence.WellFormed :=
    sites.before.transferVertexDart_wellFormed hzero _ _ _
  have hsecond : sites.afterSecondOccurrence.WellFormed :=
    sites.afterFirstOccurrence.transferVertexDart_wellFormed hfirst _ _ _
  have hx : sites.afterOldX.WellFormed :=
    sites.afterSecondOccurrence.joinVertexCorners_wellFormed hsecond _ _
  exact sites.afterOldX.joinVertexCorners_wellFormed hx _ _

theorem splice_edgeCount (hhost : host.WellFormed) :
    sites.splice.edgeCount = host.edgeCount + 36 := by
  have hsum := host.disjointSum_edgeCount oneInThreeCrossoverIncidenceCode
    hhost oneInThreeCrossoverIncidenceCode_wellFormed
  have hcell := oneInThreeCrossoverIncidenceCode_counts.2.1
  change (host.disjointSum oneInThreeCrossoverIncidenceCode).edgeCount =
    host.edgeCount + 36
  rw [hsum, hcell]

/-- Planarity data for the physical four-contact attachment. The
first attachment joins separate host and cell components. The later
three attachments require corridors in the stated intermediate maps.
The displayed predecessor rows ensure that each old clause occurrence
is detached from its current old-variable rotation. -/
structure PlanarCorridors where
  predecessorX :
    sites.before.rotation (sites.oldDart sites.predecessorX) =
      sites.oldDart sites.occurrenceX
  firstSeparated :
    let split := sites.before.detachVertexDart
      (sites.oldDart sites.predecessorX)
      (sites.oldDart sites.occurrenceX)
    ∃ hsplit : split.WellFormed,
      ¬ (split.componentPermutationSystem hsplit).Connected
        (split.rotation (sites.oldDart sites.occurrenceX))
        (split.rotation (sites.cellDart 25))
  predecessorY :
    sites.afterFirstOccurrence.rotation
      (sites.oldDart sites.predecessorY) =
      sites.oldDart sites.occurrenceY
  secondSameFace :
    let split := sites.afterFirstOccurrence.detachVertexDart
      (sites.oldDart sites.predecessorY)
      (sites.oldDart sites.occurrenceY)
    ∃ hsplit : split.WellFormed,
      (split.facePermutation hsplit).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceY))
        (split.rotation (sites.cellDart 43))
  oldXSameFace :
    ∃ hwell : sites.afterSecondOccurrence.WellFormed,
      (¬ (sites.afterSecondOccurrence.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.oldX) (sites.cellDart 1)) ∧
      (sites.afterSecondOccurrence.facePermutation hwell).SameCycle
        (sites.afterSecondOccurrence.rotation (sites.oldDart sites.oldX))
        (sites.afterSecondOccurrence.rotation (sites.cellDart 1))
  oldYSameFace :
    ∃ hwell : sites.afterOldX.WellFormed,
      (¬ (sites.afterOldX.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.oldY) (sites.cellDart 7)) ∧
      (sites.afterOldX.facePermutation hwell).SameCycle
        (sites.afterOldX.rotation (sites.oldDart sites.oldY))
        (sites.afterOldX.rotation (sites.cellDart 7))

theorem oldDart_ne_cellDart
    (old : Fin host.dartCount) (cell : Fin 72) :
    sites.oldDart old ≠ sites.cellDart cell := by
  intro h
  have hsum := finSumFinEquiv.injective h
  cases hsum

/-- One chronological adjacent crossing is planar under the exact
four local corridor certificates. Each of its two occurrence moves
preserves the old edge pairing; the final two joins identify the
gadget's reused-variable contacts with the old variable cycles. -/
theorem splice_isPlanar
    (hhost : host.IsPlanar)
    (corridors : sites.PlanarCorridors) :
    sites.splice.IsPlanar := by
  have hzero : sites.before.IsPlanar :=
    disjointSum_isPlanar host oneInThreeCrossoverIncidenceCode
      hhost crossover_isPlanar
  have hfirstSplit :
      (sites.before.detachVertexDart
        (sites.oldDart sites.predecessorX)
        (sites.oldDart sites.occurrenceX)).IsPlanar :=
    sites.before.detachVertexDart_isPlanar hzero
      (sites.oldDart sites.predecessorX)
      (sites.oldDart sites.occurrenceX)
      corridors.predecessorX
  obtain ⟨_, hfirstSep⟩ := corridors.firstSeparated
  have hfirst : sites.afterFirstOccurrence.IsPlanar :=
    sites.before.transferVertexDart_isPlanar_of_separateComponents
      (sites.oldDart sites.predecessorX)
      (sites.oldDart sites.occurrenceX) (sites.cellDart 25)
      hfirstSplit (by simpa using hfirstSep)
  have hsecondSplit :
      (sites.afterFirstOccurrence.detachVertexDart
        (sites.oldDart sites.predecessorY)
        (sites.oldDart sites.occurrenceY)).IsPlanar :=
    sites.afterFirstOccurrence.detachVertexDart_isPlanar hfirst
      (sites.oldDart sites.predecessorY)
      (sites.oldDart sites.occurrenceY)
      corridors.predecessorY
  obtain ⟨_, hsecondFace⟩ := corridors.secondSameFace
  have hsecond : sites.afterSecondOccurrence.IsPlanar :=
    sites.afterFirstOccurrence.transferVertexDart_isPlanar_of_sameFace
      hfirst.1 (sites.oldDart sites.predecessorY)
      (sites.oldDart sites.occurrenceY) (sites.cellDart 43)
      corridors.predecessorY
      (sites.oldDart_ne_cellDart _ _).symm
      hsecondSplit (by simpa using hsecondFace)
  obtain ⟨_, hxSeparate, hxFace⟩ := corridors.oldXSameFace
  have hx : sites.afterOldX.IsPlanar :=
    sites.afterSecondOccurrence.joinVertexCorners_isPlanar_of_sameFace
      hsecond (sites.oldDart sites.oldX) (sites.cellDart 1)
      (by simpa using hxSeparate) (by simpa using hxFace)
  obtain ⟨_, hySeparate, hyFace⟩ := corridors.oldYSameFace
  exact sites.afterOldX.joinVertexCorners_isPlanar_of_sameFace
    hx (sites.oldDart sites.oldY) (sites.cellDart 7)
    (by simpa using hySeparate) (by simpa using hyFace)


end CrossoverFourContactSites

end Undec.Core.Holant.Problem
