module

public import Undec.Core.Holant.Problem.PlanarPottsPendantInput
public import Undec.Core.Holant.Statement.EncodingSize
public import Mathlib.Tactic

/-!
# Public-word size for a pendant plane-map insertion

The output table has `n+2` rotation entries and `n+2` pairing entries;
all numeric entries are below `n+2`. The official variable-length
binary word is therefore quadratic in the old public word length.
This is an output-size result, not a claim that a TM2 printer has already
been built.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

private theorem encodeNatList_sum_le
    (bound : ℕ) (numbers : List ℕ)
    (hbound : ∀ value ∈ numbers, value < bound) :
    (numbers.map (fun value => 1 + (encodeNat value).length)).sum ≤
      numbers.length * (bound + 1) := by
  induction numbers with
  | nil => simp
  | cons value rest inductionHypothesis =>
      have hvalue : value < bound := hbound value (by simp)
      have hrest : ∀ x ∈ rest, x < bound := by
        intro x hx
        exact hbound x (by simp [hx])
      have hsum := inductionHypothesis hrest
      have hword := encodeNat_length_le_self_add_one value
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        1 + (encodeNat value).length +
            (rest.map (fun x => 1 + (encodeNat x).length)).sum ≤
          (bound + 1) + rest.length * (bound + 1) := by omega
        _ = (rest.length + 1) * (bound + 1) := by ring

/-- Any certified `n`-dart plane map has an official public word of
length at most `2(n+1)^2+4`. This bound uses the actual binary table
encoding, rather than treating a dart index as unit cost. -/
theorem encodePlanarPottsInput_length_le_dartCount
    (input : PlanarPottsInput) :
    (encodePlanarPottsInput input).length ≤
      2 * (input.val.dartCount + 1) ^ 2 + 4 := by
  let n := input.val.dartCount
  let rotationTable : List ℕ :=
    List.ofFn (fun dart : Fin n => (input.val.rotation dart).val)
  let pairingTable : List ℕ :=
    List.ofFn (fun dart : Fin n => (input.val.pairing dart).val)
  let table := rotationTable ++ pairingTable
  have htable (value : ℕ) (hmem : value ∈ table) : value < n := by
    rcases List.mem_append.mp hmem with hrotation | hpairing
    · obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrotation
      exact (input.val.rotation dart).isLt
    · obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hpairing
      exact (input.val.pairing dart).isLt
  have hsum := encodeNatList_sum_le n table htable
  have hlength : table.length = 2 * n := by
    simp [table, rotationTable, pairingTable]
    omega
  have hnat := encodeNat_length_le_self_add_one n
  have hword :
      (encodePlanarPottsInput input).length =
        3 + (encodeNat n).length +
          2 + (table.map (fun value =>
            1 + (encodeNat value).length)).sum := by
    simp [encodePlanarPottsInput, encodePair_length,
      encodeList_length, table, rotationTable, pairingTable, n]
    omega
  rw [hword]
  calc
    3 + (encodeNat n).length + 2 +
        (table.map (fun value => 1 + (encodeNat value).length)).sum ≤
      3 + (n + 1) + 2 + table.length * (n + 1) := by omega
    _ = 3 + (n + 1) + 2 + (2 * n) * (n + 1) := by rw [hlength]
    _ ≤ 2 * (n + 1) ^ 2 + 4 := by nlinarith

/-- Quadratic output-size bound paid by the old complete public map
word. The new dart count is exactly two larger. -/
theorem encodePlanarPottsInput_pendant_length_le
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    (encodePlanarPottsInput (pendantPlanarPottsInput input site)).length ≤
      2 * ((encodePlanarPottsInput input).length + 3) ^ 2 + 4 := by
  have hnew := encodePlanarPottsInput_length_le_dartCount
    (pendantPlanarPottsInput input site)
  rw [pendantPlanarPottsInput_dartCount] at hnew
  rw [show input.val.dartCount + 2 + 1 =
    input.val.dartCount + 3 by omega] at hnew
  have hold := dartCount_le_encodePlanarPottsInput_length input
  have hpow : (input.val.dartCount + 3) ^ 2 ≤
      ((encodePlanarPottsInput input).length + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  omega

end Undec.Core.Holant.Problem
