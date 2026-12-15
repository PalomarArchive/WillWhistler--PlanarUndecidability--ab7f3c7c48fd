module

public import Undec.Core.Holant.Bridge.PottsGeometricFieldMoment
public import Undec.Core.Holant.Complexity.Structured.GeometricPowerFromFrames
public import Undec.Core.Holant.Statement.RationalScalarProgram
public import Undec.Core.Holant.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Source-paid fixed-field geometric Potts nodes

The official Potts input word generates one physical frame for every
sample exponent. The whole framed schedule is retained for each row, so
the `k`th node is computed by doubling once for each of its first `k`
frames. A binary exponent without those frames is clamped to their count.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

/-- The numeric geometric node row, with every output bit paid by the
source word's physical sample schedule. -/
noncomputable def pottsGeometricNaturalNodeProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding (listBitEncoding natBitEncoding) :=
  ((retainedWordRow geometricPowerAtFramedIndex).comp
    ((Program.identity (listBitEncoding natBitEncoding)).fanout
      (Program.identity (listBitEncoding natBitEncoding)))).comp
        pottsWordSampleIndices

theorem pottsGeometricNaturalNodeProgram_run
    (input : PlanarPottsInput) :
    pottsGeometricNaturalNodeProgram.run input =
      List.ofFn (fun k : Fin (planarPottsWordSampleCount input) =>
        2 ^ k.val) := by
  simp only [pottsGeometricNaturalNodeProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    pottsWordSampleIndices_run, retainedWordRow_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < planarPottsWordSampleCount input := by
      simpa using hleft
    simp [geometricPowerAtFramedIndex_run,
      List.getElem_map]
    omega

/-- Costed node-list producer for any fixed exact field presentation. -/
noncomputable def pottsGeometricNodeProgram
    {d : ℕ} (P : Presentation d) : PottsMomentNodeProgram P :=
  (mapFramedList
    (P.rationalScalarProgram.comp naturalToRational)).comp
      pottsGeometricNaturalNodeProgram

theorem pottsGeometricNodeProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlanarPottsInput) :
    (pottsGeometricNodeProgram P).run input =
      pottsFieldGeometricNodes P input := by
  simp only [pottsGeometricNodeProgram, Program.comp_run,
    mapFramedList_run, pottsGeometricNaturalNodeProgram_run,
    List.map_ofFn]
  unfold pottsFieldGeometricNodes
  congr 1
  funext index
  simp [naturalToRational_run,
    Presentation.rationalScalarProgram_run]

end Undec.Core.Holant.Bridge
