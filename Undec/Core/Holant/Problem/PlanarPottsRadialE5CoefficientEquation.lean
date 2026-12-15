module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5PhaseCardinality
public import Undec.Core.Holant.Bridge.PottsE5ConditionalPaddedReduction

/-!
# The E5 coefficient equation from a physical per-phase flow formula

The finite selection reindexing and the source port-weight algebra
are unconditional. This module isolates the remaining geometric
obligation: for each source-edge phase subset, the official selected
radial graph's flow coefficient equals `q-1` raised to the component
count of the selected source port system.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Polynomial
open scoped Classical

/-- The sorted lower-dart representative list has one entry per
source edge occurrence. -/
theorem radialE5SourceSortedLength_eq_edgeCount
    (source : PlanarPottsInput) :
    (planarPottsSortedEdgeRepresentatives source.val).length =
      source.val.edgeCount := by
  rw [planarPottsSortedEdgeRepresentatives_length,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      source.val source.property.1]

/-- Transport a numbered source-edge tile subset to positions in
the ascending source lower-dart representative list. -/
noncomputable def radialE5SourceSortedSelection
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives source.val).length) :=
  (Equiv.finsetCongr
    (Fin.castOrderIso
      (radialE5SourceSortedLength_eq_edgeCount source).symm).toEquiv)
    verticalTiles

/-- The exact physical flow-value formula needed for the E5 radial
coefficient identity. The selected set is the canonical actual
public edge subset, not an abstract chosen-path surrogate. -/
def RadialE5PhysicalFlowValue (q : ℕ) : Prop :=
  ∀ (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)),
    flowSupportCoefficient (q : ℤ)
      (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
      (planarPottsSortedSelectedDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) =
      ((q : ℤ) - 1) ^
        (planarPottsSelectedPortSystem source
          (planarPottsSortedSelectedDarts source
            (radialE5SourceSortedSelection source verticalTiles))
          k).componentCount

/-- At one positive radial width, the official integer coefficient
equals the selected source port-weight sum under the exact per-phase
physical flow-value premise. -/
theorem radialE5TargetCoeff_eq_portWeightSum_of_physicalFlowValue
    (q : ℕ) (source : PlanarPottsInput)
    (k : ℕ) (hk : 0 < k)
    (hphysical : RadialE5PhysicalFlowValue q) :
    (flowSupportPolynomial (q : ℤ)
      (planarPottsEdgeRepresentatives
        (radialSourceE5Input source k hk).val)
      (planarPottsSubsetGraphicRank
        (radialSourceE5Input source k hk))).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) =
      ∑ verticalTiles : Finset (Fin source.val.edgeCount),
        ((q : ℤ) - 1) ^
          (planarPottsSelectedPortSystem source
            (planarPottsSortedSelectedDarts source
              (radialE5SourceSortedSelection source verticalTiles))
            k).componentCount := by
  rw [radialE5TargetCoeff_eq_phaseSubsetSum]
  apply Finset.sum_congr rfl
  intro verticalTiles _
  rw [ite_eq_left (radialE5EdgesOfVerticalTiles_card
    source k hk verticalTiles)]
  exact hphysical source k hk verticalTiles

/-- The exact rational diagonal identity at one positive radial
width. The integer-to-rational cast is explicit. -/
theorem radialE5TargetCoeff_eq_diagonal_of_physicalFlowValue
    (q : ℕ) (source : PlanarPottsInput)
    (k : ℕ) (hk : 0 < k)
    (hphysical : RadialE5PhysicalFlowValue q) :
    ((flowSupportPolynomial (q : ℤ)
      (planarPottsEdgeRepresentatives
        (radialSourceE5Input source k hk).val)
      (planarPottsSubsetGraphicRank
        (radialSourceE5Input source k hk))).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) : ℚ) =
      ((q : ℚ) - 1) ^
        (k * (source.val.vertexCount -
          planarPottsSubsetGraphicRank source
            (planarPottsEdgeRepresentatives source.val))) *
        ((planarPottsDiagonalRankPolynomial source).map
          (Int.castRingHom ℚ)).eval (1 + ((q : ℚ) - 1) ^ k) := by
  have hinteger := radialE5TargetCoeff_eq_portWeightSum_of_physicalFlowValue
    q source k hk hphysical
  have hsum :
      (∑ verticalTiles : Finset (Fin source.val.edgeCount),
        ((q : ℤ) - 1) ^
          (planarPottsSelectedPortSystem source
            (planarPottsSortedSelectedDarts source
              (radialE5SourceSortedSelection source verticalTiles))
            k).componentCount) =
        ∑ selected : Finset
          (Fin (planarPottsSortedEdgeRepresentatives source.val).length),
          ((q : ℤ) - 1) ^
            (planarPottsSelectedPortSystem source
              (planarPottsSortedSelectedDarts source selected) k).componentCount := by
    apply Finset.sum_equiv
      (Equiv.finsetCongr
        (Fin.castOrderIso
          (radialE5SourceSortedLength_eq_edgeCount source).symm).toEquiv)
    · intro verticalTiles
      simp
    · intro verticalTiles _
      rfl
  rw [hsum] at hinteger
  have hrational := congrArg (fun value : ℤ => (value : ℚ)) hinteger
  exact hrational.trans
    (planarPottsPortWeightSum_fixedQ_eq_diagonal source q k)

/-- The exact coefficient-row equation consumed by the existing
conditional E5 public reduction follows from the one per-phase
physical flow-value formula. -/
theorem radialE5CoefficientEquation_of_physicalFlowValue
    (q : ℕ) (hphysical : RadialE5PhysicalFlowValue q) :
    RadialE5CoefficientEquation q := by
  intro source
  unfold radialE5IntrinsicCoefficientRow
  apply List.map_congr_left
  intro predecessor _
  simpa only [radialE5DiagonalNode] using
    radialE5TargetCoeff_eq_diagonal_of_physicalFlowValue
      q source (predecessor + 1) (Nat.succ_pos _) hphysical

end Undec.Core.Holant.Problem
