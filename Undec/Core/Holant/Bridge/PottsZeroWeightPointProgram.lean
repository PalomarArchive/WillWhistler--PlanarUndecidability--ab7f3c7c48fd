module

public import Undec.Core.Holant.Problem.PlanarPottsZeroWeight
public import Undec.Core.Holant.Bridge.PottsDegeneratePointProgram
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphCodeProgram

/-!
# Exact zero edge-weight Potts evaluator

The public vertex-root scanner writes one unit marker for each rotation
orbit. Fixed-field unary powering then computes the number of free
`q`-state spin assignments, with the public output encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding

/-- The standard TM2 writes one marker per canonical vertex root. -/
noncomputable def pottsZeroWeightVertexMarkersProgram :
    Program PlanarPottsInput (List Unit)
      pottsInputBitEncoding (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant N unitBitEncoding ())).comp
      pottsSourceVertexRepresentativesProgram

@[simp] theorem pottsZeroWeightVertexMarkersProgram_length
    (input : PlanarPottsInput) :
    (pottsZeroWeightVertexMarkersProgram.run input).length =
      planarPottsCanonicalVertexCount input := by
  simp [pottsZeroWeightVertexMarkersProgram,
    pottsCanonicalGraphVertexCount_eq]

/-- Exact standard-TM2 evaluator at edge weight zero for every fixed
number of colours, including zero colours. -/
noncomputable def pottsZeroWeightPointProgram
    (q : ℕ) (P : Presentation q) :
    Program PlanarPottsInput P.K
      pottsInputBitEncoding (valueBitEncoding P) := by
  let markers := pottsZeroWeightVertexMarkersProgram
  let base := constant pottsInputBitEncoding P.bitEncoding (q : P.K)
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  exact (presentationValueEncodingAdapters P).toStatementProgram.comp
    power

theorem pottsZeroWeightPointProgram_correct
    (q : ℕ) (P : Presentation q)
    (input : PlanarPottsInput) :
    (pottsZeroWeightPointProgram q P).run input =
      planarPottsQPointValue P.K q 0 input := by
  rw [planarPottsZeroWeightPoint_eq_pow]
  simp [pottsZeroWeightPointProgram,
    ValueEncodingAdapters.toStatementProgram,
    pottsZeroWeightVertexMarkersProgram_length]

end Undec.Core.Holant.Bridge
