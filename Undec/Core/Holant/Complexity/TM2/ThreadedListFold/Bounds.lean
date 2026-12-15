module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Run

/-!
# Polynomial bounds for threaded framed-list folds

One polynomial bounds every prefix state of the public input.  That single
invariant controls both client-input growth and the replacement word
collected after each call.  The physical list encoding bounds the number of
calls and every occurring entry; no decoded numeric field controls a loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-- Common envelope for every embedded client input. -/
noncomputable def stepInputPolynomial
    (stateBound : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.C 2 * stateBound +
    Polynomial.X + 1

@[simp]
theorem stepInputPolynomial_eval
    (stateBound : Polynomial ℕ)
    (inputSize : ℕ) :
    (stepInputPolynomial stateBound).eval inputSize =
      2 * stateBound.eval inputSize +
        inputSize + 1 := by
  simp [stepInputPolynomial]

/-- Concrete polynomial for the complete threaded host. -/
noncomputable def foldTimePolynomial
    (stateBound : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.X *
      (witness.time.comp
          (stepInputPolynomial stateBound) +
        Polynomial.C 2 * stateBound +
        Polynomial.C 6 *
          (Polynomial.X + 1)) +
    Polynomial.C 3 * stateBound +
    Polynomial.C 4

@[simp]
theorem foldTimePolynomial_eval
    (stateBound : Polynomial ℕ)
    (inputSize : ℕ) :
    (foldTimePolynomial witness stateBound).eval
        inputSize =
      inputSize *
          (witness.time.eval
              ((stepInputPolynomial
                stateBound).eval inputSize) +
            2 * stateBound.eval inputSize +
            6 * (inputSize + 1)) +
        3 * stateBound.eval inputSize + 4 := by
  simp [foldTimePolynomial]

/-- A displayed prefix has the state-size bound promised by the public
invariant. -/
theorem prefixStateSize_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries consumed remaining : List Entry)
    (hsplit : entries = consumed ++ remaining) :
    stateEncoding.size
        (stateAfter step initial consumed) ≤
      stateBound.eval
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries)) :=
  hstate initial entries consumed remaining hsplit

/-- Every client input assembled at a physical entry fits the common
state/entry envelope. -/
theorem clientInputSize_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries consumed remaining : List Entry)
    (entry : Entry)
    (hsplit :
      entries = consumed ++ entry :: remaining) :
    (stepInputEncoding stateEncoding
        entryEncoding).size
        (stateAfter step initial consumed, entry) ≤
      (stepInputPolynomial stateBound).eval
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries)) := by
  let inputSize :=
    (inputEncoding stateEncoding
      entryEncoding).size (initial, entries)
  have hcurrent :=
    prefixStateSize_le
      (stateEncoding := stateEncoding)
      (entryEncoding := entryEncoding)
      stateBound hstate initial entries consumed
      (entry :: remaining) hsplit
  have hmember : entry ∈ entries := by
    rw [hsplit]
    simp
  have hentry :=
    entrySize_le_inputSize
      stateEncoding entryEncoding initial hmember
  simp only [inputEncoding, stepInputEncoding,
    prodBitEncoding_size] at hcurrent hentry ⊢
  rw [stepInputPolynomial_eval]
  omega

/-- The client time at every call is bounded by its polynomial evaluated
at the common public-input envelope. -/
theorem clientTime_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries consumed remaining : List Entry)
    (entry : Entry)
    (hsplit :
      entries = consumed ++ entry :: remaining) :
    clientTime witness
        (stateAfter step initial consumed) entry ≤
      witness.time.eval
        ((stepInputPolynomial stateBound).eval
          ((inputEncoding stateEncoding
            entryEncoding).size
              (initial, entries))) := by
  have hinput :=
    clientInputSize_le
      (stateEncoding := stateEncoding)
      (entryEncoding := entryEncoding)
      stateBound hstate initial entries consumed
      remaining entry hsplit
  have hmono :=
    polynomial_eval_mono witness.time hinput
  simpa [clientTime, BitEncoding.size] using hmono

/-- One complete entry phase fits a uniform bound depending only on the
original public input. -/
theorem entryTime_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries consumed remaining : List Entry)
    (entry : Entry)
    (hsplit :
      entries = consumed ++ entry :: remaining) :
    entryTime witness
        (stateAfter step initial consumed) entry ≤
      witness.time.eval
          ((stepInputPolynomial stateBound).eval
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries))) +
        2 * stateBound.eval
          ((inputEncoding stateEncoding
            entryEncoding).size
              (initial, entries)) +
        6 *
          ((inputEncoding stateEncoding
            entryEncoding).size
              (initial, entries) + 1) := by
  let inputSize :=
    (inputEncoding stateEncoding
      entryEncoding).size (initial, entries)
  have hcurrent :=
    prefixStateSize_le
      (stateEncoding := stateEncoding)
      (entryEncoding := entryEncoding)
      stateBound hstate initial entries consumed
      (entry :: remaining) hsplit
  have hnextSplit :
      entries =
        (consumed ++ [entry]) ++ remaining := by
    simpa [List.append_assoc] using hsplit
  have hnext :=
    prefixStateSize_le
      (stateEncoding := stateEncoding)
      (entryEncoding := entryEncoding)
      stateBound hstate initial entries
      (consumed ++ [entry]) remaining hnextSplit
  have hmember : entry ∈ entries := by
    rw [hsplit]
    simp
  have hentry :=
    entrySize_le_inputSize
      stateEncoding entryEncoding initial hmember
  have hclient :=
    clientTime_le witness stateBound hstate
      initial entries consumed remaining entry hsplit
  rw [stateAfter_append_singleton] at hnext
  simp only [entryTime,
    TM2FramedList.payloadFrame_length]
  simp only [inputEncoding,
    BitEncoding.size] at hcurrent hnext hentry hclient ⊢
  omega

/-- Recursive aggregation of the uniform per-entry bound from an arbitrary
displayed prefix. -/
theorem foldScanTime_le_of_split
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries consumed remaining : List Entry)
    (hsplit : entries = consumed ++ remaining) :
    foldScanTime witness
        (stateAfter step initial consumed) remaining ≤
      remaining.length *
        (witness.time.eval
            ((stepInputPolynomial stateBound).eval
              ((inputEncoding stateEncoding
                entryEncoding).size
                  (initial, entries))) +
          2 * stateBound.eval
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries)) +
          6 *
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries) + 1)) := by
  induction remaining generalizing consumed with
  | nil =>
      simp [foldScanTime]
  | cons entry remaining induction =>
      let perEntry :=
        witness.time.eval
            ((stepInputPolynomial stateBound).eval
              ((inputEncoding stateEncoding
                entryEncoding).size
                  (initial, entries))) +
          2 * stateBound.eval
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries)) +
          6 *
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries) + 1)
      have hhead :=
        entryTime_le witness stateBound hstate
          initial entries consumed remaining entry hsplit
      have htailSplit :
          entries =
            (consumed ++ [entry]) ++ remaining := by
        simpa [List.append_assoc] using hsplit
      have htailRaw :=
        induction (consumed ++ [entry]) htailSplit
      have hstateEq :
          stateAfter step initial
              (consumed ++ [entry]) =
            step
              (stateAfter step initial consumed,
                entry) :=
        stateAfter_append_singleton
          step initial consumed entry
      rw [hstateEq] at htailRaw
      have htail :
          foldScanTime witness
              (step
                (stateAfter step initial consumed,
                  entry))
              remaining ≤
            remaining.length * perEntry := by
        simpa [perEntry] using htailRaw
      change
        entryTime witness
              (stateAfter step initial consumed) entry +
            foldScanTime witness
              (step
                (stateAfter step initial consumed,
                  entry))
              remaining ≤
          (entry :: remaining).length * perEntry
      change
        entryTime witness
            (stateAfter step initial consumed) entry ≤
          perEntry at hhead
      calc
        entryTime witness
              (stateAfter step initial consumed) entry +
            foldScanTime witness
              (step
                (stateAfter step initial consumed,
                  entry))
              remaining
            ≤ perEntry +
                remaining.length * perEntry :=
          Nat.add_le_add hhead htail
        _ = (entry :: remaining).length *
              perEntry := by
          simp [Nat.add_mul, Nat.add_comm]

/-- The complete recursive scan is bounded by one public-input polynomial
expression. -/
theorem foldScanTime_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries : List Entry) :
    foldScanTime witness initial entries ≤
      (inputEncoding stateEncoding
        entryEncoding).size (initial, entries) *
        (witness.time.eval
            ((stepInputPolynomial stateBound).eval
              ((inputEncoding stateEncoding
                entryEncoding).size
                  (initial, entries))) +
          2 * stateBound.eval
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries)) +
          6 *
            ((inputEncoding stateEncoding
              entryEncoding).size
                (initial, entries) + 1)) := by
  let perEntry :=
    witness.time.eval
        ((stepInputPolynomial stateBound).eval
          ((inputEncoding stateEncoding
            entryEncoding).size
              (initial, entries))) +
      2 * stateBound.eval
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries)) +
      6 *
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries) + 1)
  have hscan :=
    foldScanTime_le_of_split witness
      stateBound hstate initial entries [] entries
      (by simp)
  have hlength :=
    entriesLength_le_inputSize
      stateEncoding entryEncoding initial entries
  have hscan' :
      foldScanTime witness initial entries ≤
        entries.length * perEntry := by
    simpa [perEntry] using hscan
  exact hscan'.trans
    (Nat.mul_le_mul_right perEntry hlength)

/-- The complete exact run fits the declared host polynomial. -/
theorem foldRunTime_le
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound)
    (initial : State)
    (entries : List Entry) :
    foldRunTime witness initial entries ≤
      (foldTimePolynomial witness stateBound).eval
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries)) := by
  let inputSize :=
    (inputEncoding stateEncoding
      entryEncoding).size (initial, entries)
  have hscan :=
    foldScanTime_le witness stateBound hstate
      initial entries
  have hinitial :=
    hstate initial entries [] entries (by simp)
  have hfinal :=
    hstate initial entries entries [] (by simp)
  change
    foldScanTime witness initial entries ≤
      inputSize *
        (witness.time.eval
            ((stepInputPolynomial
              stateBound).eval inputSize) +
          2 * stateBound.eval inputSize +
          6 * (inputSize + 1)) at hscan
  change
    stateEncoding.size initial ≤
      stateBound.eval inputSize at hinitial
  change
    stateEncoding.size
        (stateAfter step initial entries) ≤
      stateBound.eval inputSize at hfinal
  change
    foldRunTime witness initial entries ≤
      (foldTimePolynomial
        witness stateBound).eval inputSize
  rw [foldTimePolynomial_eval]
  unfold foldRunTime
  omega

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
