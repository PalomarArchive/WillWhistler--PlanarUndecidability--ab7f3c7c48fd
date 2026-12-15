module

public import Undec.Core.Holant.Diagram.RawGlueFoldMachineInvariant
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold

/-!
# Uniform encoded-state bound for the interface-glue machine

The physical boundary-table driver may contain entries after the requested
arity is exhausted.  This bound covers every prefix of every framed driver
and every initial raw state, including malformed codes and arbitrary binary
counters.  It discharges the generic threaded TM2 host's explicit
intermediate-state growth premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

/-- Every physical prefix has encoded state size bounded by one cubic in
the complete framed input word. -/
theorem glueFoldMachineStep_stateSize_le
    (code : RawShapeCode)
    (outer arity : ℕ)
    (entries consumed remaining : List ℕ)
    (hpieces : entries = consumed ++ remaining) :
    let initial : GlueFoldMachineState :=
      ((outer, arity), code)
    let inputSize :=
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding).size (initial, entries)
    glueFoldMachineStateEncoding.size
        (stateAfter glueFoldMachineStep initial consumed) ≤
      100 * (inputSize + 1) ^ 3 := by
  dsimp only
  let current :=
    stateAfter glueFoldMachineStep
      ((outer, arity), code) consumed
  let size := bitEncoding.size code
  let outerSize := natBitEncoding.size outer
  let aritySize := natBitEncoding.size arity
  let driverSize :=
    (listBitEncoding natBitEncoding).size entries
  let consumedSize :=
    natBitEncoding.size consumed.length
  let inputSize :=
    (inputEncoding glueFoldMachineStateEncoding
      natBitEncoding).size
        (((outer, arity), code), entries)
  have hinput :
      inputSize =
        2 * (2 * (2 * outerSize + 1 + aritySize) +
          1 + size) + 1 + driverSize := by
    simp [inputSize,
      glueFoldMachineStateEncoding,
      size, outerSize, aritySize, driverSize]
  have hshape : size ≤ inputSize := by omega
  have houter : outerSize ≤ inputSize := by omega
  have harity : aritySize ≤ inputSize := by omega
  have hdriver : driverSize ≤ inputSize := by omega
  have hprefix : consumed.length ≤ entries.length := by
    rw [hpieces]
    simp
  have hlen :=
    length_le_listEncodingTokenCount
      natBitEncoding entries
  have hdriverExact :=
    listBitEncoding_size natBitEncoding entries
  have hconsumedSize : consumedSize ≤ inputSize := by
    have hnat : consumedSize ≤ consumed.length := by
      change natBitEncoding.size consumed.length ≤
        consumed.length
      rw [natBitEncoding_size_eq_natSize]
      exact natSize_le_self consumed.length
    dsimp [driverSize] at hdriver
    omega
  have hinvariant :=
    glueFoldMachineStep_prefixInvariant
      code outer arity consumed
  have hcurrent :
      bitEncoding.size current.2 ≤
        2 * (size *
          (2 * (size *
            (size + consumedSize + 2) + 1) + 1) + 1) := by
    exact hinvariant.tables.bitSize_le
  have hremaining :
      natBitEncoding.size current.1.2 ≤ aritySize := by
    exact natBitEncoding_size_mono
      hinvariant.remainingLe
  have hcurrentOuter :
      natBitEncoding.size current.1.1 = outerSize := by
    rw [hinvariant.outerEq]
  have hstate :
      glueFoldMachineStateEncoding.size current =
        2 * (2 * natBitEncoding.size current.1.1 +
          1 + natBitEncoding.size current.1.2) +
          1 + bitEncoding.size current.2 := by
    simp [glueFoldMachineStateEncoding]
  have hcodeMajor :
      bitEncoding.size current.2 ≤
        2 * (inputSize *
          (2 * (inputSize *
            (2 * inputSize + 2) + 1) + 1) + 1) := by
    calc
      bitEncoding.size current.2 ≤
          2 * (size *
            (2 * (size *
              (size + consumedSize + 2) + 1) + 1) + 1) :=
        hcurrent
      _ ≤
          2 * (inputSize *
            (2 * (inputSize *
              (2 * inputSize + 2) + 1) + 1) + 1) := by
        gcongr; omega
  rw [show
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding).size
          (((outer, arity), code), entries) =
        inputSize from rfl]
  rw [show
      stateAfter glueFoldMachineStep
          ((outer, arity), code) consumed =
        current from rfl]
  rw [hstate, hcurrentOuter]
  nlinarith [sq_nonneg (inputSize : ℤ)]

/-- The generic framed-list host receives its full prefix-state growth
certificate with an explicit cubic monomial. -/
theorem glueFoldMachineStep_intermediateSizeBound :
    IntermediateStateSizeBound
      glueFoldMachineStateEncoding natBitEncoding
      glueFoldMachineStep
      (monomialMajorant 100 3) := by
  intro initial entries consumed remaining hpieces
  rcases initial with ⟨⟨outer, arity⟩, code⟩
  simpa only [monomialMajorant_eval] using
    glueFoldMachineStep_stateSize_le
      code outer arity entries consumed remaining
      hpieces

end Undec.Core.Holant.Diagram.RawShapeCode
