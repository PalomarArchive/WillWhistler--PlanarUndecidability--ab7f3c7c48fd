module

public import Undec.Core.Holant.Bridge.PottsGeometricNodeProgram
public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarExpansionAlgebra
public import Undec.Core.Holant.Statement.FieldPowerProgram
public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Mathlib.Tactic

/-!
# Source-paid nodes for fixed-scalar parallel interpolation

The public sample schedule carries one physical frame per exponent.
The `k`th field node is `(1+v)^(k+1)-1`; taking only its first `k+1`
frames pays for the power. This is the node side of fixed-scalar
parallel interpolation, separate from the actual query writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N

/-- One physical node client. If the supplied index exceeds the
framed schedule, the exponent is clamped to its actual length. -/
noncomputable def pottsThickeningNodeAtFramedIndex
    {d : ℕ} (P : Presentation d) (v : P.K) :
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
    (mapFramedList (constant N unitBitEncoding ())).comp firstFrames
  let base : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding (1 + v)
  let one : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding 1
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  exact P.subtractionProgram.comp (power.fanout one)

@[simp] theorem pottsThickeningNodeAtFramedIndex_run
    {d : ℕ} (P : Presentation d) (v : P.K)
    (schedule : List ℕ) (index : ℕ) :
    (pottsThickeningNodeAtFramedIndex P v).run
      (schedule, index) =
        (1 + v) ^ min (index + 1) schedule.length - 1 := by
  simp [pottsThickeningNodeAtFramedIndex]

/-- All interpolation nodes are printed from the official input-paid
sample schedule, with no unbounded binary-to-unary conversion. -/
noncomputable def pottsThickeningNodeProgram
    {d : ℕ} (P : Presentation d) (v : P.K) :
    Program PlanarPottsInput (List P.K)
      pottsInputBitEncoding (listBitEncoding P.bitEncoding) :=
  ((retainedWordRow (pottsThickeningNodeAtFramedIndex P v)).comp
    ((Program.identity NL).fanout (Program.identity NL))).comp
      pottsWordSampleIndices

theorem pottsThickeningNodeProgram_run
    {d : ℕ} (P : Presentation d) (v : P.K)
    (input : PlanarPottsInput) :
    (pottsThickeningNodeProgram P v).run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        (1 + v) ^ (index.val + 1) - 1) := by
  simp only [pottsThickeningNodeProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    pottsWordSampleIndices_run, retainedWordRow_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < planarPottsWordSampleCount input := by
      simpa using hleft
    simp [pottsThickeningNodeAtFramedIndex_run,
      List.getElem_map, hindex]

/-- The physical node list is distinct whenever `1+v` is nonzero
and has infinite multiplicative order. -/
theorem pottsThickeningNodeProgram_nodup
    {d : ℕ} (P : Presentation d) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v))
    (input : PlanarPottsInput) :
    ((pottsThickeningNodeProgram P v).run input).Nodup := by
  rw [pottsThickeningNodeProgram_run]
  apply List.nodup_ofFn.mpr
  intro i j hij
  have hindex : i.val + 1 = j.val + 1 :=
    pottsScalarThickeningNodes_injective v hy0 hy hij
  exact Fin.ext (by omega)

end Undec.Core.Holant.Bridge
