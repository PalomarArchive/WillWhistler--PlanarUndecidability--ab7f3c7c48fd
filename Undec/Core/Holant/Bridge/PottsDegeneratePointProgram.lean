module

public import Undec.Core.Holant.Problem.PlanarPottsOneState
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphEdgeRowsProgram
public import Undec.Core.Holant.Bridge.ChallengeValueMachine
public import Undec.Core.Holant.Statement.FieldPowerProgram

/-!
# Exact polynomial-time zero- and one-state Potts evaluators

The zero-state value is the fixed field zero. For one state, the
source-paid smaller-dart row gives one physical marker per edge and
the fixed-field power machine multiplies `1 + v` that many times.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
private abbrev NL := listBitEncoding N

theorem pottsCanonicalEdgeDartsProgram_length
    (input : PlanarPottsInput) :
    (pottsCanonicalEdgeDartsProgram.run input).length =
      (planarPottsEdgeRepresentatives input.val).card := by
  rw [pottsCanonicalEdgeDartsProgram_correct]
  simp only [List.length_map]
  rw [(pottsCanonicalEdgeDartsProgram_perm_representatives input).length_eq]
  exact Finset.length_toList _

/-- Every official nonempty zero-state Potts source has the exact
field-zero answer, printed by a constant standard TM2. -/
noncomputable def pottsZeroStatePointProgram
    (P : Presentation 0) :
    Program PlanarPottsInput P.K
      pottsInputBitEncoding (valueBitEncoding P) :=
  constant pottsInputBitEncoding (valueBitEncoding P) 0

theorem pottsZeroStatePointProgram_correct
    (P : Presentation 0) (v : P.K)
    (input : PlanarPottsInput) :
    (pottsZeroStatePointProgram P).run input =
      planarPottsQPointValue P.K 0 v input := by
  simp [pottsZeroStatePointProgram,
    planarPottsZeroStatePoint_eq_zero]

/-- One physical unit marker per represented undirected edge. -/
noncomputable def pottsOneStateEdgeMarkersProgram :
    Program PlanarPottsInput (List Unit)
      pottsInputBitEncoding (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant N unitBitEncoding ())).comp
      pottsCanonicalEdgeDartsProgram

@[simp] theorem pottsOneStateEdgeMarkersProgram_length
    (input : PlanarPottsInput) :
    (pottsOneStateEdgeMarkersProgram.run input).length =
      (planarPottsEdgeRepresentatives input.val).card := by
  simp [pottsOneStateEdgeMarkersProgram,
    pottsCanonicalEdgeDartsProgram_length]

/-- Standard TM2 for the one-state point at a fixed presented edge
weight, including its exact public field-value encoding. -/
noncomputable def pottsOneStatePointProgram
    (P : Presentation 1) (v : P.K) :
    Program PlanarPottsInput P.K
      pottsInputBitEncoding (valueBitEncoding P) := by
  let markers := pottsOneStateEdgeMarkersProgram
  let base := constant pottsInputBitEncoding P.bitEncoding (1 + v)
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  exact (presentationValueEncodingAdapters P).toStatementProgram.comp
    power

theorem pottsOneStatePointProgram_correct
    (P : Presentation 1) (v : P.K)
    (input : PlanarPottsInput) :
    (pottsOneStatePointProgram P v).run input =
      planarPottsQPointValue P.K 1 v input := by
  rw [planarPottsOneStatePoint_eq_pow]
  simp [pottsOneStatePointProgram,
    ValueEncodingAdapters.toStatementProgram,
    pottsOneStateEdgeMarkersProgram_length]

end Undec.Core.Holant.Bridge
