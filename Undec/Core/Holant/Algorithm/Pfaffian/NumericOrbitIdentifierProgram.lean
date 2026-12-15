module

public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanBridge

/-!
# Polynomial-time orbit identifier from a framed successor table

The input explicitly contains the complete numeric successor table and one
starting dart. A standard two-tape program generates one physical marker
per table entry, performs the certified scan, and projects the minimum.
For permutation tables this is the canonical numeric orbit identifier.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "natRow" => listBitEncoding N
local notation "pairN" => prodBitEncoding N N
local notation "scanStateEncoding" => prodBitEncoding natRow pairN
local notation "identifierInputEncoding" => prodBitEncoding natRow N

/-- Compute the smallest numeric index seen after as many successor steps
as the input table has entries. Out-of-range successors default to zero. -/
noncomputable def numericOrbitIdentifierProgram :
    Program (List ℕ × ℕ) ℕ
      identifierInputEncoding N := by
  let table : Program _ _ identifierInputEncoding natRow :=
    projectFirst natRow N
  let start : Program _ _ identifierInputEncoding N :=
    projectSecond natRow N
  let initial : Program _ _ identifierInputEncoding
      scanStateEncoding :=
    table.fanout (start.fanout start)
  let markers : Program _ _ identifierInputEncoding
      (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant N unitBitEncoding ())).comp table
  let scanInput : Program _ _ identifierInputEncoding
      (inputEncoding scanStateEncoding unitBitEncoding) :=
    initial.fanout markers
  let scanned : Program _ _ identifierInputEncoding
      scanStateEncoding :=
    numericOrbitScanFoldProgram.comp scanInput
  let result : Program _ _ scanStateEncoding N :=
    (projectSecond N N).comp
      (projectSecond natRow pairN)
  exact result.comp scanned

theorem numericOrbitIdentifierProgram_run
    (table : List ℕ) (start : ℕ) :
    numericOrbitIdentifierProgram.run (table, start) =
      (stateAfter numericOrbitMarkerStep
        (table, (start, start))
        (List.replicate table.length ())).2.2 := by
  have hconstant :
      (constant N unitBitEncoding ()).run =
        (fun _ : ℕ => ()) := by
    funext value
    rfl
  simp [numericOrbitIdentifierProgram, hconstant]

/-- On a finite permutation table, the certified TM2 program returns the
same orbit identifier as the mathematical face construction. -/
theorem numericOrbitIdentifierProgram_permutation
    {count : ℕ} (step : Fin count → Fin count)
    (dart : Fin count) :
    numericOrbitIdentifierProgram.run
        (numericSuccessorTable step, dart.val) =
      (permutationOrbitId step dart).val := by
  rw [numericOrbitIdentifierProgram_run,
    numericSuccessorTable_length]
  exact numericOrbitScan_eq_permutationOrbitId step dart

/-- Specialization to the numbered face rotation of a combinatorial map. -/
theorem numericOrbitIdentifierProgram_mapFaceId
    (code : Undec.Core.Holant.Source.MapCode)
    (dart : Fin code.dartCount) :
    numericOrbitIdentifierProgram.run
        (numericSuccessorTable code.faceRotation,
          dart.val) =
      (mapFaceId code dart).val := by
  exact numericOrbitIdentifierProgram_permutation
    code.faceRotation dart

end Undec.Core.Holant.Algorithm.Pfaffian
