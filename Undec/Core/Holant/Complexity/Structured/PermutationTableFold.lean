module

public import Undec.Core.Holant.Complexity.Structured.PermutationTableStep
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Ring

/-!
# Source-paid fold for variable-width permutation tables

The step machine is iterated over physically framed position indices.
All intermediate table and word sizes are charged to the complete input
word, including every original table cell and every position frame.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "natListEncoding" => (listBitEncoding natBitEncoding)
local notation "tableWordStateEncoding" =>
  (prodBitEncoding natListEncoding natListEncoding)

private theorem natBitEncoding_size_le_succ_self (value : ℕ) :
    natBitEncoding.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

private theorem tableImage_size_le
    (table : List ℕ) (position bound : ℕ)
    (htable : ∀ value ∈ table,
      natBitEncoding.size value ≤ bound) :
    natBitEncoding.size (table[position]?.getD 0) ≤ bound := by
  cases hlookup : table[position]? with
  | none =>
      have hzero : (Computability.encodeNat 0).length = 0 := by
        change natBitEncoding.size 0 = 0
        rw [natBitEncoding_size_eq_natSize]
        rfl
      simp only [Option.getD_none]
      change (Computability.encodeNat 0).length ≤ bound
      rw [hzero]
      exact Nat.zero_le bound
  | some value =>
      have hmem : value ∈ table := by
        obtain ⟨hposition, hvalue⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        simpa [hvalue] using List.getElem_mem hposition
      simpa [hlookup] using htable value hmem

private theorem eliminationStep_table_length
    (table word : List ℕ) (position : ℕ) :
    (permutationTableEliminationStep.run
      ((table, word), position)).1.length = table.length := by
  simp [permutationTableEliminationStep_run]

private theorem eliminationStep_word_length_le
    (table word : List ℕ) (position : ℕ) :
    (permutationTableEliminationStep.run
      ((table, word), position)).2.length ≤
        word.length + 2 * table.length := by
  simp only [permutationTableEliminationStep_run,
    List.length_append]
  exact Nat.add_le_add_left
    (tableTranspositionPath_length_le
      position (table[position]?.getD 0) table) _

private theorem eliminationStep_table_value_size_le
    (table word : List ℕ) (position bound : ℕ)
    (htable : ∀ value ∈ table,
      natBitEncoding.size value ≤ bound)
    (hposition : natBitEncoding.size position ≤ bound) :
    ∀ value ∈ (permutationTableEliminationStep.run
      ((table, word), position)).1,
      natBitEncoding.size value ≤ bound := by
  intro value hvalue
  simp only [permutationTableEliminationStep_run] at hvalue
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hvalue
  by_cases hfirst : old = position
  · simp only [ite_eq_left hfirst]
    exact tableImage_size_le table position bound htable
  · by_cases hsecond : old = table[position]?.getD 0
    · simp only [ite_eq_right hfirst, ite_eq_left hsecond]
      exact hposition
    · simpa only [ite_eq_right hfirst, ite_eq_right hsecond] using
        htable old hold

private theorem eliminationStep_word_value_size_le
    (table word : List ℕ) (position bound : ℕ)
    (hword : ∀ value ∈ word,
      natBitEncoding.size value ≤ bound)
    (htableLength : table.length + 1 ≤ bound) :
    ∀ value ∈ (permutationTableEliminationStep.run
      ((table, word), position)).2,
      natBitEncoding.size value ≤ bound := by
  intro value hvalue
  simp only [permutationTableEliminationStep_run] at hvalue
  rcases List.mem_append.mp hvalue with hold | hpath
  · exact hword value hold
  · have hlt := tableTranspositionPath_mem_lt
      position (table[position]?.getD 0) table hpath
    have hsize := natBitEncoding_size_le_succ_self value
    omega

private theorem eliminationInput_budget
    (table word entries : List ℕ) :
    let N := (inputEncoding tableWordStateEncoding
      natBitEncoding).size ((table, word), entries)
    table.length ≤ N ∧ word.length ≤ N ∧ entries.length ≤ N ∧
      (∀ value ∈ table, natBitEncoding.size value ≤ N) ∧
      (∀ value ∈ word, natBitEncoding.size value ≤ N) ∧
      (∀ value ∈ entries, natBitEncoding.size value ≤ N) := by
  dsimp only
  let N := (inputEncoding tableWordStateEncoding
    natBitEncoding).size ((table, word), entries)
  have hN : N =
      2 * (2 * (listBitEncoding natBitEncoding).size table + 1 +
        (listBitEncoding natBitEncoding).size word) + 1 +
        (listBitEncoding natBitEncoding).size entries := by
    dsimp [N, inputEncoding]
    rw [prodBitEncoding_size, prodBitEncoding_size]
  have htableLength := length_le_listBitEncodingSize natBitEncoding table
  have hwordLength := length_le_listBitEncodingSize natBitEncoding word
  have hentriesLength := length_le_listBitEncodingSize natBitEncoding entries
  have htableValue (value : ℕ) (h : value ∈ table) :=
    elementSize_le_listBitEncodingSize natBitEncoding h
  have hwordValue (value : ℕ) (h : value ∈ word) :=
    elementSize_le_listBitEncodingSize natBitEncoding h
  have hentriesValue (value : ℕ) (h : value ∈ entries) :=
    elementSize_le_listBitEncodingSize natBitEncoding h
  simp only [natBitEncoding_size] at htableValue hwordValue hentriesValue
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro value h
    have := htableValue value h
    change (Computability.encodeNat value).length ≤ N
    omega
  · intro value h
    have := hwordValue value h
    change (Computability.encodeNat value).length ≤ N
    omega
  · intro value h
    have := hentriesValue value h
    change (Computability.encodeNat value).length ≤ N
    omega

private theorem eliminationState_invariant
    (initialTable initialWord entries consumed : List ℕ)
    (hcontained : ∀ value ∈ consumed, value ∈ entries) :
    let N := (inputEncoding tableWordStateEncoding
      natBitEncoding).size ((initialTable, initialWord), entries)
    let state := stateAfter permutationTableEliminationStep.run
      (initialTable, initialWord) consumed
    state.1.length = initialTable.length ∧
      state.2.length ≤ initialWord.length +
        2 * initialTable.length * consumed.length ∧
      (∀ value ∈ state.1, natBitEncoding.size value ≤ N + 1) ∧
      (∀ value ∈ state.2, natBitEncoding.size value ≤ N + 1) := by
  let N := (inputEncoding tableWordStateEncoding
    natBitEncoding).size ((initialTable, initialWord), entries)
  have hbudget := eliminationInput_budget
    initialTable initialWord entries
  dsimp only at hbudget
  obtain ⟨hinitialTableLength, hinitialWordLength,
    hentriesLength, hinitialTableValue,
    hinitialWordValue, hentriesValue⟩ := hbudget
  induction consumed using List.reverseRecOn with
  | nil =>
      dsimp [stateAfter]
      refine ⟨rfl, by simp, ?_, ?_⟩
      · intro value hvalue
        have hvalueSize := hinitialTableValue value hvalue
        change (Computability.encodeNat value).length ≤ N at hvalueSize
        change (Computability.encodeNat value).length ≤ N + 1
        omega

      · intro value hvalue
        have hvalueSize := hinitialWordValue value hvalue
        change (Computability.encodeNat value).length ≤ N at hvalueSize
        change (Computability.encodeNat value).length ≤ N + 1
        omega
  | append_singleton used position ih =>
      have hused : ∀ value ∈ used, value ∈ entries := by
        intro value hvalue
        exact hcontained value (List.mem_append.mpr
          (Or.inl hvalue))
      have hpositionMem : position ∈ entries :=
        hcontained position (List.mem_append.mpr
          (Or.inr (by simp)))
      have hpositionSize : natBitEncoding.size position ≤ N + 1 := by
        have := hentriesValue position hpositionMem
        omega
      obtain ⟨htableLength, hwordLength,
        htableValue, hwordValue⟩ := ih hused
      let state := stateAfter permutationTableEliminationStep.run
        (initialTable, initialWord) used
      change state.1.length = initialTable.length at htableLength
      change state.2.length ≤ initialWord.length +
        2 * initialTable.length * used.length at hwordLength
      have hstep : stateAfter permutationTableEliminationStep.run
          (initialTable, initialWord) (used ++ [position]) =
          permutationTableEliminationStep.run (state, position) := by
        simp [state, stateAfter]
      change
        (stateAfter permutationTableEliminationStep.run
          (initialTable, initialWord) (used ++ [position])).1.length =
            initialTable.length ∧
        (stateAfter permutationTableEliminationStep.run
          (initialTable, initialWord) (used ++ [position])).2.length ≤
            initialWord.length +
              2 * initialTable.length * (used ++ [position]).length ∧
        (∀ value ∈ (stateAfter permutationTableEliminationStep.run
          (initialTable, initialWord) (used ++ [position])).1,
          natBitEncoding.size value ≤ N + 1) ∧
        (∀ value ∈ (stateAfter permutationTableEliminationStep.run
          (initialTable, initialWord) (used ++ [position])).2,
          natBitEncoding.size value ≤ N + 1)
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (eliminationStep_table_length
          state.1 state.2 position).trans htableLength
      · have hwordStep := eliminationStep_word_length_le
          state.1 state.2 position
        have hwordStep' :
            (permutationTableEliminationStep.run
              (state, position)).2.length ≤
                state.2.length + 2 * state.1.length := by
          simpa only [Prod.mk.eta] using hwordStep
        simp only [List.length_append, List.length_singleton]
        rw [Nat.mul_add]
        omega
      · exact eliminationStep_table_value_size_le
          state.1 state.2 position (N + 1)
          htableValue hpositionSize
      · apply eliminationStep_word_value_size_le
          state.1 state.2 position (N + 1) hwordValue
        omega

/-- Every intermediate state of the framed fold is cubically bounded by
the complete source word, including all source position frames. -/
theorem permutationTableEliminationStep_intermediateSize :
    IntermediateStateSizeBound tableWordStateEncoding
      natBitEncoding permutationTableEliminationStep.run
      (Undec.Core.Holant.Complexity.monomialMajorant 32 3) := by
  intro initial entries consumed remaining hprefix
  rcases initial with ⟨initialTable, initialWord⟩
  let N := (inputEncoding tableWordStateEncoding
    natBitEncoding).size ((initialTable, initialWord), entries)
  let B := N + 1
  let state := stateAfter permutationTableEliminationStep.run
    (initialTable, initialWord) consumed
  have hcontained : ∀ value ∈ consumed, value ∈ entries := by
    intro value hvalue
    rw [hprefix]
    exact List.mem_append.mpr (Or.inl hvalue)
  have hconsumedLength : consumed.length ≤ entries.length := by
    have h := congrArg List.length hprefix
    simp only [List.length_append] at h
    omega
  obtain ⟨hinitialTableLength, hinitialWordLength,
    hentriesLength, _, _, _⟩ :=
    eliminationInput_budget initialTable initialWord entries
  obtain ⟨htableLength, hwordLength,
    htableValue, hwordValue⟩ :=
    eliminationState_invariant initialTable initialWord
      entries consumed hcontained
  change state.1.length = initialTable.length at htableLength
  change state.2.length ≤ initialWord.length +
    2 * initialTable.length * consumed.length at hwordLength
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
  have hB3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B (by omega)
  have hB_le_B2 : B ≤ B ^ 2 :=
    Nat.le_self_pow (by decide) B
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htableLenB : state.1.length ≤ B := by omega
  have hconsumedB : consumed.length ≤ B := by omega
  have hwordLenB3 : state.2.length ≤ 3 * B ^ 2 := by
    have hprod :
        2 * initialTable.length * consumed.length ≤
          2 * B ^ 2 := by
      calc
        2 * initialTable.length * consumed.length ≤
            2 * B * consumed.length := by
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (by omega))
        _ ≤ 2 * B * B :=
          Nat.mul_le_mul_left _ hconsumedB
        _ = 2 * B ^ 2 := by ring
    omega
  have htableSize := listBitEncoding_size_le
    natBitEncoding state.1 B
    (by intro value hvalue; exact htableValue value hvalue)
  have hwordSize := listBitEncoding_size_le
    natBitEncoding state.2 B
    (by intro value hvalue; exact hwordValue value hvalue)
  have htableSize6 : (natListEncoding).size state.1 ≤
      6 * B ^ 2 := by
    calc
      (natListEncoding).size state.1 ≤
          2 * (state.1.length * (B + 1) + 1) := htableSize
      _ ≤ 2 * (B * (2 * B) + 1) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul htableLenB (by omega)
      _ = 4 * B ^ 2 + 2 := by ring
      _ ≤ 6 * B ^ 2 := by omega
  have hwordSize14 : (natListEncoding).size state.2 ≤
      14 * B ^ 3 := by
    calc
      (natListEncoding).size state.2 ≤
          2 * (state.2.length * (B + 1) + 1) := hwordSize
      _ ≤ 2 * ((3 * B ^ 2) * (2 * B) + 1) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul hwordLenB3 (by omega)
      _ = 12 * B ^ 3 + 2 := by ring
      _ ≤ 14 * B ^ 3 := by omega
  change (tableWordStateEncoding).size state ≤
    (Undec.Core.Holant.Complexity.monomialMajorant 32 3).eval N
  rw [Undec.Core.Holant.Complexity.monomialMajorant_eval]
  change (tableWordStateEncoding).size state ≤ 32 * B ^ 3
  rw [prodBitEncoding_size]
  omega

/-- A standard TM2 folds the exact elimination step over any supplied
framed list of positions. -/
noncomputable def permutationTableEliminationFold :
    Program ((List ℕ × List ℕ) × List ℕ)
      (List ℕ × List ℕ)
      (inputEncoding tableWordStateEncoding natBitEncoding)
      tableWordStateEncoding :=
  threadedListFold tableWordStateEncoding natBitEncoding
    permutationTableEliminationStep 32 3
    permutationTableEliminationStep_intermediateSize

@[simp] theorem permutationTableEliminationFold_run
    (initialTable initialWord positions : List ℕ) :
    permutationTableEliminationFold.run
        ((initialTable, initialWord), positions) =
      stateAfter permutationTableEliminationStep.run
        (initialTable, initialWord) positions :=
  rfl

end Undec.Core.Holant.Complexity.Structured
