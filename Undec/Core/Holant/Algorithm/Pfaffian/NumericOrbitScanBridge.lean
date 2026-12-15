module

public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanFold
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Relating numeric orbit scans to canonical face identifiers

A finite permutation supplied as a complete framed numeric successor table
can be scanned for exactly one table-length orbit. The encoded scan result
agrees with the orbit minimum used by the proof-side face identifier.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Source

private abbrev N := natBitEncoding
private abbrev natRow := listBitEncoding N
private abbrev scanStateEncoding :=
  prodBitEncoding natRow (prodBitEncoding N N)

/-- A complete numbered successor table for a finite map. -/
def numericSuccessorTable {count : ℕ}
    (step : Fin count → Fin count) : List ℕ :=
  List.ofFn (fun dart => (step dart).val)

@[simp] theorem numericSuccessorTable_length
    {count : ℕ} (step : Fin count → Fin count) :
    (numericSuccessorTable step).length = count := by
  simp [numericSuccessorTable]

@[simp] theorem numericSuccessorTable_getD
    {count : ℕ} (step : Fin count → Fin count)
    (dart : Fin count) :
    (numericSuccessorTable step)[dart.val]?.getD 0 =
      (step dart).val := by
  simp [numericSuccessorTable]

/-- The exact finite state reached by a bounded scan, retaining both the
current dart and the minimum seen so far. -/
def numericOrbitAux {count : ℕ}
    (step : Fin count → Fin count) :
    ℕ → Fin count → ℕ → Fin count × ℕ
  | 0, dart, minimum => (dart, minimum)
  | fuel + 1, dart, minimum =>
      let next := step dart
      numericOrbitAux step fuel next (min minimum next.val)

theorem numericOrbitAux_min_eq_orbitMinAux
    {count : ℕ} (step : Fin count → Fin count)
    (fuel : ℕ) (dart : Fin count) (minimum : ℕ) :
    (numericOrbitAux step fuel dart minimum).2 =
      MapCode.orbitMinAux step fuel dart minimum := by
  induction fuel generalizing dart minimum with
  | zero => rfl
  | succ fuel ih =>
      exact ih (step dart) (min minimum (step dart).val)

/-- The threaded physical-marker scan reproduces the finite successor
recursion, including its current dart. -/
theorem numericOrbitScan_eq_aux
    {count : ℕ} (step : Fin count → Fin count)
    (fuel : ℕ) (dart : Fin count) (minimum : ℕ) :
    stateAfter numericOrbitMarkerStep
      (numericSuccessorTable step, (dart.val, minimum))
      (List.replicate fuel ()) =
    (numericSuccessorTable step,
      ((numericOrbitAux step fuel dart minimum).1.val,
        (numericOrbitAux step fuel dart minimum).2)) := by
  induction fuel generalizing dart minimum with
  | zero =>
      rfl
  | succ fuel ih =>
      simp only [List.replicate_succ,
        stateAfter, List.foldl_cons,
        numericOrbitMarkerStep,
        numericOrbitScanStep,
        numericSuccessorTable_getD]
      exact ih (step dart) (min minimum (step dart).val)

/-- The scan returns the exact canonical permutation-orbit identifier. -/
theorem numericOrbitScan_eq_permutationOrbitId
    {count : ℕ} (step : Fin count → Fin count)
    (dart : Fin count) :
    (stateAfter numericOrbitMarkerStep
      (numericSuccessorTable step, (dart.val, dart.val))
      (List.replicate count ())).2.2 =
    (permutationOrbitId step dart).val := by
  rw [numericOrbitScan_eq_aux,
    numericOrbitAux_min_eq_orbitMinAux]
  rfl

end Undec.Core.Holant.Algorithm.Pfaffian
