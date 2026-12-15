module

public import Undec.Core.Holant.Problem.PlanarPottsAnyColourPolynomial
public import Undec.Core.Holant.Bridge.ChallengeEncoding
public import Mathlib.Tactic

/-!
# Fixed-colour response size on public plane maps

The proper-colouring count is at most the number of all dart-colour
assignments. For fixed `q`, this gives a linear binary answer bound
without a complexity assumption on the counting problem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Statement

/-- The number of proper colourings is bounded by all dart-colour
assignments, including when `q` is zero. -/
theorem planarQColouringCount_le_pow_dartCount
    (q : ℕ) (input : PlanarPottsInput) :
    planarQColouringCount q input ≤ q ^ input.val.dartCount := by
  unfold planarQColouringCount
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      if ProperQColouring q input.val colour then 1 else 0) ≤
        ∑ _colour : Fin input.val.dartCount → Fin q, 1 := by
      apply Finset.sum_le_sum
      intro colour _
      split_ifs <;> omega
    _ = q ^ input.val.dartCount := by simp

/-- A fixed number of colours gives a linear bit bound in the dart
count for every exact colouring answer. -/
theorem planarQColouringCount_natSize_le
    (q : ℕ) (input : PlanarPottsInput) :
    Nat.size (planarQColouringCount q input) ≤
      q * input.val.dartCount + 1 := by
  let d := input.val.dartCount
  have hq : q ≤ 2 ^ q := by
    have h := Nat.lt_two_pow_self (n := q)
    omega
  have hvalue : planarQColouringCount q input ≤
      2 ^ (q * d) := by
    calc
      planarQColouringCount q input ≤ q ^ d :=
        planarQColouringCount_le_pow_dartCount q input
      _ ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hq d
      _ = 2 ^ (q * d) := by rw [pow_mul]
  apply Nat.size_le.mpr
  have hpositive : 0 < 2 ^ (q * d) := pow_pos (by omega) _
  calc
    planarQColouringCount q input ≤ 2 ^ (q * d) := hvalue
    _ < 2 ^ (q * d + 1) := by
      rw [pow_succ]
      omega

/-- The canonical public natural word obeys the same fixed-`q`
linear response bound. -/
theorem planarQColouringCount_encodeNat_length_le
    (q : ℕ) (input : PlanarPottsInput) :
    (encodeNat (planarQColouringCount q input)).length ≤
      q * input.val.dartCount + 1 := by
  rw [encodeNat_length_eq_natSize]
  exact planarQColouringCount_natSize_le q input

/-- The public query word itself pays for the colouring answer bits. -/
theorem planarQColouringCount_encodeNat_length_le_publicWord
    (q : ℕ) (input : PlanarPottsInput) :
    (encodeNat (planarQColouringCount q input)).length ≤
      q * (encodePlanarPottsInput input).length + 1 := by
  have hdart := dartCount_le_encodePlanarPottsInput_length input
  have hanswer := planarQColouringCount_encodeNat_length_le q input
  have hmul := Nat.mul_le_mul_left q hdart
  omega

/-- For any ordered query row, the full colouring-answer transcript is
bounded by a fixed linear multiple of the public query transcript.
This also covers nested rows after they have been flattened. -/
theorem planarQColouringCount_responseList_length_le_queryList
    (q : ℕ) (queries : List PlanarPottsInput) :
    (encodeList encodeNat
      (queries.map (planarQColouringCount q))).length ≤
      (q + 2) *
        (encodeList encodePlanarPottsInput queries).length := by
  induction queries with
  | nil =>
      simp [encodeList_length]
  | cons query rest ih =>
      simp only [List.map_cons, encodeList_length_cons]
      have hentry :=
        planarQColouringCount_encodeNat_length_le_publicWord q query
      have hmul :
          q * (encodePlanarPottsInput query).length ≤
            (q + 2) * (encodePlanarPottsInput query).length :=
        Nat.mul_le_mul_right _ (by omega)
      have hentry' :
          1 + (encodeNat (planarQColouringCount q query)).length ≤
            (q + 2) * (1 + (encodePlanarPottsInput query).length) := by
        nlinarith
      calc
        1 + (encodeNat (planarQColouringCount q query)).length +
            (encodeList encodeNat
              (rest.map (planarQColouringCount q))).length ≤
          (q + 2) * (1 + (encodePlanarPottsInput query).length) +
            (q + 2) *
              (encodeList encodePlanarPottsInput rest).length :=
          Nat.add_le_add hentry' ih
        _ = (q + 2) *
            (1 + (encodePlanarPottsInput query).length +
              (encodeList encodePlanarPottsInput rest).length) := by ring

end Undec.Core.Holant.Problem
