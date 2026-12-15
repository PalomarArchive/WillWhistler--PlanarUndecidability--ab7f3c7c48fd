module

public import Undec.Core.Holant.Bridge.PottsPartitionLoopScalarRecovery
public import Undec.Core.Holant.Bridge.PottsSeriesFactorProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram

/-!
# Source-paid scalar recovery for a medial Potts cable

The closed value of the physical medial query has an abstract smoothing
sum. Its Potts value at weight one is obtained by multiplying by the
loop value to the number of source vertices and dividing by the same
value to the number of source edges. Both exponents are read from the
public plane map. The physical query and its value equation are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

/-- Apply the medial normalization to one framed exact-field answer.
The fixed cable width is `u`; its loop value is `d ^ u`. -/
noncomputable def pottsMedialScalarRecoveryProgram
    {d : ℕ} (P : Presentation d) (u : ℕ) :
    Program (PlanarPottsInput × List P.K) P.K
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let Values := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Values
  let source : Program _ PlanarPottsInput Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Values
  let markers := pottsSourceEdgeMarkersProgram.comp source
  let base := constant Input P.bitEncoding ((d ^ u : ℕ) : P.K)
  let denominator := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  let numerator := partitionLoopScalarRecoveryProgram P (d ^ u)
  exact P.divisionProgram.comp (numerator.fanout denominator)

@[simp] theorem pottsMedialScalarRecoveryProgram_run
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsMedialScalarRecoveryProgram P u).run (input, answers) =
      (((d : P.K) ^ u) ^ input.val.vertexCount *
        answers[0]?.getD 0) /
        (((d : P.K) ^ u) ^ input.val.edgeCount) := by
  have hcount :
      (planarPottsSortedEdgeRepresentatives input.val).length =
        input.val.edgeCount := by
    rw [planarPottsSortedEdgeRepresentatives_length]
    exact planarPottsEdgeRepresentatives_card_eq_edgeCount
      input.val input.property.1
  simp [pottsMedialScalarRecoveryProgram,
    pottsSourceEdgeMarkersProgram_run, hcount, Nat.cast_pow]

/-- A physical medial value with the cross-multiplied Potts identity
is recovered exactly when the cable loop value is nonzero. -/
theorem pottsMedialScalarRecoveryProgram_correct_of_value
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (hloop : (d : P.K) ^ u ≠ 0)
    (input : PlanarPottsInput) (physicalValue : P.K)
    (hvalue :
      ((d : P.K) ^ u) ^ input.val.vertexCount * physicalValue =
        ((d : P.K) ^ u) ^ input.val.edgeCount *
          planarPottsQPointValue P.K (d ^ (2 * u)) 1 input) :
    (pottsMedialScalarRecoveryProgram P u).run
      (input, [physicalValue]) =
        planarPottsQPointValue P.K (d ^ (2 * u)) 1 input := by
  rw [pottsMedialScalarRecoveryProgram_run]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  rw [hvalue]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hloop)

/-- On a positive-width cable over a domain with at least two states,
the physical loop value is nonzero in the exact characteristic-zero
presentation. -/
theorem pottsMedialScalarRecoveryProgram_correct
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (hd : 2 ≤ d) (input : PlanarPottsInput) (physicalValue : P.K)
    (hvalue :
      ((d : P.K) ^ u) ^ input.val.vertexCount * physicalValue =
        ((d : P.K) ^ u) ^ input.val.edgeCount *
          planarPottsQPointValue P.K (d ^ (2 * u)) 1 input) :
    (pottsMedialScalarRecoveryProgram P u).run
      (input, [physicalValue]) =
        planarPottsQPointValue P.K (d ^ (2 * u)) 1 input := by
  have hdpos : 0 < d := by omega
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  have hdK : (d : P.K) ≠ 0 := by
    simpa using (algebraMap ℚ P.K).injective.ne hdQ
  exact pottsMedialScalarRecoveryProgram_correct_of_value
    P u (pow_ne_zero u hdK) input physicalValue hvalue

end Undec.Core.Holant.Bridge
