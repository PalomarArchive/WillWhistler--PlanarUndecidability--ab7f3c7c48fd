module

public import Undec.Core.Holant.Bridge.PottsThickeningNodeProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Mathlib.Tactic

/-!
# Source-paid fixed-field nodes for series interpolation

The `i`th node is the effective edge weight of an `i+1` edge series
path. The full source word supplies a framed sample schedule; taking
its first `i+1` entries pays for both field powers. Division is total
even at exceptional parameters, while distinctness is proved under
the explicit nonzero and non-torsion assumptions.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N

/-- One physically bounded series node. Beyond the supplied schedule
the path length is clamped to its actual number of frames. -/
noncomputable def pottsSeriesNodeAtFramedIndex
    {d : ℕ} (P : Presentation d) (q v : P.K) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding NL N) P.bitEncoding := by
  let Input := prodBitEncoding NL N
  let schedule : Program _ (List ℕ) Input NL :=
    projectFirst NL N
  let index : Program _ ℕ Input N :=
    projectSecond NL N
  let firstFrames : Program _ (List ℕ) Input NL :=
    (takeFramedList N).comp
      ((successor.comp index).fanout schedule)
  let markers : Program _ (List Unit) Input
      (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant N unitBitEncoding ())).comp
      firstFrames
  let qScalar : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding q
  let vScalar : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding v
  let qPlusV : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding (q + v)
  let wholePower := P.fieldPowerMarkersProgram.comp
    (qPlusV.fanout markers)
  let edgePower := P.fieldPowerMarkersProgram.comp
    (vScalar.fanout markers)
  let delta := P.subtractionProgram.comp
    (wholePower.fanout edgePower)
  let factor := P.divisionProgram.comp
    (delta.fanout qScalar)
  exact P.divisionProgram.comp (edgePower.fanout factor)

@[simp] theorem pottsSeriesNodeAtFramedIndex_run
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (schedule : List ℕ) (index : ℕ) :
    (pottsSeriesNodeAtFramedIndex P q v).run
      (schedule, index) =
        pottsScalarSeriesWeight q v
          (min (index + 1) schedule.length) := by
  simp [pottsSeriesNodeAtFramedIndex,
    pottsScalarSeriesWeight, pottsScalarSeriesFactor]

/-- All series nodes are computed with the physical public-word
sample schedule as a standard-TM2 framed row. -/
noncomputable def pottsSeriesNodeProgram
    {d : ℕ} (P : Presentation d) (q v : P.K) :
    Program PlanarPottsInput (List P.K)
      pottsInputBitEncoding (listBitEncoding P.bitEncoding) :=
  ((retainedWordRow (pottsSeriesNodeAtFramedIndex P q v)).comp
    ((Program.identity NL).fanout (Program.identity NL))).comp
      pottsWordSampleIndices

theorem pottsSeriesNodeProgram_run
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (input : PlanarPottsInput) :
    (pottsSeriesNodeProgram P q v).run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        pottsScalarSeriesWeight q v (index.val + 1)) := by
  simp only [pottsSeriesNodeProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    pottsWordSampleIndices_run, retainedWordRow_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < planarPottsWordSampleCount input := by
      simpa using hleft
    simp [pottsSeriesNodeAtFramedIndex_run,
      List.getElem_map, hindex]

/-- The physical series nodes are distinct on the generic series
branch, with the precise hypotheses of the scalar algebra lemma. -/
theorem pottsSeriesNodeProgram_nodup
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (hq : q ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + q / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + q / v))
    (input : PlanarPottsInput) :
    ((pottsSeriesNodeProgram P q v).run input).Nodup := by
  rw [pottsSeriesNodeProgram_run]
  apply List.nodup_ofFn.mpr
  intro i j hij
  have hindex : i.val = j.val :=
    pottsScalarSeriesNodes_injective q v hq hv hx0 hx hij
  exact Fin.ext hindex

end Undec.Core.Holant.Bridge
