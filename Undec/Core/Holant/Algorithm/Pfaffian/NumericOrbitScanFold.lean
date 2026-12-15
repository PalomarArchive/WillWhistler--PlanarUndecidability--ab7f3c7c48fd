module

public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanProgram
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold

/-!
# Polynomial-time numeric orbit scans over physical markers

The orbit table is retained throughout a scan. Each physical unit marker
causes one successor lookup and a minimum update. The explicit intermediate
state bound makes the threaded standard TM2 endpoint valid even for an
arbitrary number of markers.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "natRow" => listBitEncoding N
local notation "scanStateEncoding" =>
  prodBitEncoding natRow (prodBitEncoding N N)

/-- The successor obtained from a framed numeric table has binary size
bounded by the size of the whole table. -/
theorem numericOrbitLookup_size_le
    (table : List ℕ) (current : ℕ) :
    natBitEncoding.size (table[current]?.getD 0) ≤
      (natRow).size table := by
  cases h : table[current]? with
  | none =>
      simp only [Option.getD_none]
      rw [show natBitEncoding.size 0 = 0 by
        exact natBitEncoding_size_eq_natSize 0]
      omega
  | some successor =>
      have hmem : successor ∈ table :=
        List.mem_of_getElem? h
      simpa only [h, Option.getD_some] using
        elementSize_le_listBitEncodingSize N hmem

/-- Semantic step with a unit marker, matching the threaded-list host. -/
def numericOrbitMarkerStep
    (input : (List ℕ × (ℕ × ℕ)) × Unit) :
    List ℕ × (ℕ × ℕ) :=
  numericOrbitScanStep input.1

/-- Route the state around a unit marker and execute one certified scan
step. -/
noncomputable def numericOrbitMarkerStepProgram :
    Program ((List ℕ × (ℕ × ℕ)) × Unit)
      (List ℕ × (ℕ × ℕ))
      (stepInputEncoding scanStateEncoding unitBitEncoding)
      scanStateEncoding :=
  numericOrbitScanStepProgram.comp
    (projectFirst scanStateEncoding unitBitEncoding)

@[simp] theorem numericOrbitMarkerStepProgram_run
    (state : List ℕ × (ℕ × ℕ)) (marker : Unit) :
    numericOrbitMarkerStepProgram.run (state, marker) =
      numericOrbitMarkerStep (state, marker) :=
  rfl

/-- All prefix states retain the table, keep the current bit length below
the larger of its initial bit length and the table length, and decrease the
minimum value. -/
theorem numericOrbitScan_prefix_invariant
    (table : List ℕ) (start minimum : ℕ)
    (markers : List Unit) :
    let result :=
      stateAfter numericOrbitMarkerStep
        (table, (start, minimum)) markers
    result.1 = table ∧
      natBitEncoding.size result.2.1 ≤
        max (natBitEncoding.size start) ((natRow).size table) ∧
      result.2.2 ≤ minimum := by
  induction markers generalizing start minimum with
  | nil =>
      simp [stateAfter]
  | cons marker markers ih =>
      let next := table[start]?.getD 0
      have hnext : natBitEncoding.size next ≤ (natRow).size table :=
        numericOrbitLookup_size_le table start
      have hminimum : min minimum next ≤ minimum :=
        min_le_left _ _
      have htail := ih next (min minimum next)
      simp only [stateAfter, List.foldl_cons,
        numericOrbitMarkerStep, numericOrbitScanStep] at htail ⊢
      dsimp [next] at htail
      dsimp [next] at hnext
      rcases htail with ⟨htable, hcurrent, hmin⟩
      refine ⟨htable, ?_, ?_⟩
      · simp only [natBitEncoding_size] at hnext hcurrent ⊢
        omega
      · omega

/-- Every intermediate state of the orbit scan has at most twice the
encoded size of the complete public input. -/
theorem numericOrbitMarkerStep_prefixBound :
    IntermediateStateSizeBound
      scanStateEncoding unitBitEncoding
      numericOrbitMarkerStep
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨table, start, minimum⟩
  have hinvariant :=
    numericOrbitScan_prefix_invariant
      table start minimum consumed
  let result := stateAfter numericOrbitMarkerStep
      (table, (start, minimum)) consumed
  change result.1 = table ∧
      natBitEncoding.size result.2.1 ≤
        max (natBitEncoding.size start) ((natRow).size table) ∧
      result.2.2 ≤ minimum at hinvariant
  rcases hinvariant with ⟨htable, hcurrent, hminimum⟩
  have hminsize :
      natBitEncoding.size result.2.2 ≤ natBitEncoding.size minimum :=
    natBitEncoding_size_mono hminimum
  have hsize :
      (scanStateEncoding).size result ≤
        2 * (scanStateEncoding).size
          (table, (start, minimum)) := by
    simp only [prodBitEncoding_size] at ⊢
    rw [htable]
    omega
  calc
    (scanStateEncoding).size result ≤
        2 * (scanStateEncoding).size
          (table, (start, minimum)) := hsize
    _ ≤ (monomialMajorant 2 1).eval
          ((inputEncoding scanStateEncoding
            unitBitEncoding).size
              ((table, (start, minimum)), entries)) := by
        simp only [monomialMajorant_eval, pow_one,
          inputEncoding, prodBitEncoding_size]
        omega

/-- A standard polynomial-time two-tape program for the full scan. The
number of scan rounds is represented by a framed unit-marker list. -/
noncomputable def numericOrbitScanFoldProgram :
    Program
      ((List ℕ × (ℕ × ℕ)) × List Unit)
      (List ℕ × (ℕ × ℕ))
      (inputEncoding scanStateEncoding unitBitEncoding)
      scanStateEncoding :=
  threadedListFold
    scanStateEncoding unitBitEncoding
    numericOrbitMarkerStepProgram
    2 1 numericOrbitMarkerStep_prefixBound

@[simp] theorem numericOrbitScanFoldProgram_run
    (state : List ℕ × (ℕ × ℕ))
    (markers : List Unit) :
    numericOrbitScanFoldProgram.run (state, markers) =
      stateAfter numericOrbitMarkerStep state markers :=
  rfl

end Undec.Core.Holant.Algorithm.Pfaffian
