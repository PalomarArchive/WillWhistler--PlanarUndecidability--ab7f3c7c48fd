module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverFourContactSplice
public import Undec.Core.Holant.Source.MapDisjointSumJoin

/-!
# Join-first four-contact crossover splice

The old variable may have only its selected occurrence. Attach the
gadget input contacts to the old variable cycles before moving those
selected darts to the gadget output contacts. This retains a nonempty
old-variable vertex even in the singleton case.

The first join is planar across the two disjoint components. Three
subsequent same-face corridor resources remain explicit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 4096

private theorem disjointSum_planar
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

private theorem cell_planar :
    oneInThreeCrossoverIncidenceCode.IsPlanar := by
  have hplane := oneInThreeCrossoverIncidenceCode_isPlane
  apply (oneInThreeCrossoverIncidenceCode.isPlanar_iff_componentEulerMeasure_eq_zero
    hplane.1).mpr
  unfold MapCode.componentEulerMeasure
  rw [oneInThreeCrossoverIncidenceCode.componentCount_eq_one_of_connected
    hplane.2.2.1 hplane.2.1, hplane.2.2.2]
  norm_num

/-- Two old occurrence darts and their stage-specific predecessor darts.
A predecessor can be a gadget dart after the input contacts are joined. -/
structure CrossoverJoinFirstSites (host : MapCode) where
  occurrenceX : Fin host.dartCount
  occurrenceY : Fin host.dartCount
  predecessorX : Fin (host.dartCount + 72)
  predecessorY : Fin (host.dartCount + 72)

namespace CrossoverJoinFirstSites

variable {host : MapCode} (sites : CrossoverJoinFirstSites host)

def oldDart (_sites : CrossoverJoinFirstSites host)
    (dart : Fin host.dartCount) : Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inl dart)

def cellDart (_sites : CrossoverJoinFirstSites host)
    (dart : Fin 72) : Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inr dart)

def before (_sites : CrossoverJoinFirstSites host) : MapCode :=
  host.disjointSum oneInThreeCrossoverIncidenceCode

def afterInputX (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.before.joinVertexCorners
    (sites.oldDart sites.occurrenceX) (sites.cellDart 61)

def afterInputY (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterInputX.joinVertexCorners
    (sites.oldDart sites.occurrenceY) (sites.cellDart 7)

def afterOutputX (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterInputY.transferVertexDart
    sites.predecessorX (sites.oldDart sites.occurrenceX)
    (sites.cellDart 25)

def splice (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterOutputX.transferVertexDart
    sites.predecessorY (sites.oldDart sites.occurrenceY)
    (sites.cellDart 43)

@[simp] theorem splice_dartCount :
    sites.splice.dartCount = host.dartCount + 72 := rfl

theorem splice_pairing
    (dart : Fin (host.dartCount + 72)) :
    sites.splice.pairing dart = sites.before.pairing dart := rfl

theorem splice_wellFormed (hhost : host.WellFormed) :
    sites.splice.WellFormed := by
  have hzero : sites.before.WellFormed :=
    host.disjointSum_wellFormed oneInThreeCrossoverIncidenceCode
      hhost oneInThreeCrossoverIncidenceCode_wellFormed
  have hx : sites.afterInputX.WellFormed :=
    sites.before.joinVertexCorners_wellFormed hzero _ _
  have hy : sites.afterInputY.WellFormed :=
    sites.afterInputX.joinVertexCorners_wellFormed hx _ _
  have houtputX : sites.afterOutputX.WellFormed :=
    sites.afterInputY.transferVertexDart_wellFormed hy _ _ _
  exact sites.afterOutputX.transferVertexDart_wellFormed houtputX _ _ _

theorem splice_edgeCount (hhost : host.WellFormed) :
    sites.splice.edgeCount = host.edgeCount + 36 := by
  have hsum := host.disjointSum_edgeCount oneInThreeCrossoverIncidenceCode
    hhost oneInThreeCrossoverIncidenceCode_wellFormed
  have hcell := oneInThreeCrossoverIncidenceCode_counts.2.1
  change (host.disjointSum oneInThreeCrossoverIncidenceCode).edgeCount =
    host.edgeCount + 36
  rw [hsum, hcell]

theorem oldDart_ne_cellDart
    (old : Fin host.dartCount) (cell : Fin 72) :
    sites.oldDart old ≠ sites.cellDart cell := by
  intro h
  have hsum := finSumFinEquiv.injective h
  cases hsum

/-- Exact geometric resources for the remaining three attachments.
Distinct sites align this map operation with the two-site formula splice. -/
structure PlanarCorridors where
  occurrencesDistinct : sites.occurrenceX ≠ sites.occurrenceY
  secondInput :
    ∃ hwell : sites.afterInputX.WellFormed,
      (¬ (sites.afterInputX.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.occurrenceY) (sites.cellDart 7)) ∧
      (sites.afterInputX.facePermutation hwell).SameCycle
        (sites.afterInputX.rotation (sites.oldDart sites.occurrenceY))
        (sites.afterInputX.rotation (sites.cellDart 7))
  predecessorX :
    sites.afterInputY.rotation sites.predecessorX =
      sites.oldDart sites.occurrenceX
  firstOutput :
    let split := sites.afterInputY.detachVertexDart
      sites.predecessorX (sites.oldDart sites.occurrenceX)
    ∃ hwell : split.WellFormed,
      (split.facePermutation hwell).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceX))
        (split.rotation (sites.cellDart 25))
  predecessorY :
    sites.afterOutputX.rotation sites.predecessorY =
      sites.oldDart sites.occurrenceY
  secondOutput :
    let split := sites.afterOutputX.detachVertexDart
      sites.predecessorY (sites.oldDart sites.occurrenceY)
    ∃ hwell : split.WellFormed,
      (split.facePermutation hwell).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceY))
        (split.rotation (sites.cellDart 43))

theorem splice_isPlanar
    (hhost : host.IsPlanar)
    (corridors : sites.PlanarCorridors) :
    sites.splice.IsPlanar := by
  have hzero : sites.before.IsPlanar :=
    disjointSum_planar host oneInThreeCrossoverIncidenceCode
      hhost cell_planar
  have hfirstSeparated :
      ¬ (sites.before.componentPermutationSystem hzero.1).Connected
        (sites.before.rotation (sites.oldDart sites.occurrenceX))
        (sites.before.rotation (sites.cellDart 61)) := by
    change ¬ ((host.disjointSum oneInThreeCrossoverIncidenceCode).componentPermutationSystem
        hzero.1).Connected
      ((host.disjointSum oneInThreeCrossoverIncidenceCode).rotation
        (finSumFinEquiv (Sum.inl sites.occurrenceX)))
      ((host.disjointSum oneInThreeCrossoverIncidenceCode).rotation
        (finSumFinEquiv (Sum.inr (61 : Fin 72))))
    have hleft := host.disjointSum_rotation_left
      oneInThreeCrossoverIncidenceCode sites.occurrenceX
    have hright := host.disjointSum_rotation_right
      oneInThreeCrossoverIncidenceCode (61 : Fin 72)
    rw [hleft, hright]
    exact host.disjointSum_not_connected_left_right
      oneInThreeCrossoverIncidenceCode hhost.1
      oneInThreeCrossoverIncidenceCode_wellFormed _ _
  have hx : sites.afterInputX.IsPlanar :=
    sites.before.joinVertexCorners_isPlanar_of_not_connected
      hzero (sites.oldDart sites.occurrenceX) (sites.cellDart 61)
      hfirstSeparated
  obtain ⟨_, hySeparate, hyFace⟩ := corridors.secondInput
  have hy : sites.afterInputY.IsPlanar :=
    sites.afterInputX.joinVertexCorners_isPlanar_of_sameFace
      hx (sites.oldDart sites.occurrenceY) (sites.cellDart 7)
      (by simpa using hySeparate) (by simpa using hyFace)
  have hsplitX :
      (sites.afterInputY.detachVertexDart
        sites.predecessorX (sites.oldDart sites.occurrenceX)).IsPlanar :=
    sites.afterInputY.detachVertexDart_isPlanar hy
      sites.predecessorX (sites.oldDart sites.occurrenceX)
      corridors.predecessorX
  obtain ⟨_, hfaceX⟩ := corridors.firstOutput
  have houtX : sites.afterOutputX.IsPlanar :=
    sites.afterInputY.transferVertexDart_isPlanar_of_sameFace
      hy.1 sites.predecessorX (sites.oldDart sites.occurrenceX)
      (sites.cellDart 25) corridors.predecessorX
      (sites.oldDart_ne_cellDart _ _).symm
      hsplitX (by simpa using hfaceX)
  have hsplitY :
      (sites.afterOutputX.detachVertexDart
        sites.predecessorY (sites.oldDart sites.occurrenceY)).IsPlanar :=
    sites.afterOutputX.detachVertexDart_isPlanar houtX
      sites.predecessorY (sites.oldDart sites.occurrenceY)
      corridors.predecessorY
  obtain ⟨_, hfaceY⟩ := corridors.secondOutput
  exact sites.afterOutputX.transferVertexDart_isPlanar_of_sameFace
    houtX.1 sites.predecessorY (sites.oldDart sites.occurrenceY)
    (sites.cellDart 43) corridors.predecessorY
    (sites.oldDart_ne_cellDart _ _).symm
    hsplitY (by simpa using hfaceY)

end CrossoverJoinFirstSites

end Undec.Core.Holant.Problem
