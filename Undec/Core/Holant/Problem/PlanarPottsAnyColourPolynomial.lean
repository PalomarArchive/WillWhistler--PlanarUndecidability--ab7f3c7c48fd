module

public import Undec.Core.Holant.Problem.PlanarPottsPolynomial

/-!
# The planar Potts spin polynomial at an arbitrary colour count

The existing three-colour polynomial is the `q = 3` case. A fixed
integer `q ≥ 4` in E5 needs its own exact spin sum on the same public
plane-map source. The zero-temperature identity here is independent of
any hardness theorem at that value of `q`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Polynomial

/-- A proper `q`-colouring represented on the darts of a map. -/
def ProperQColouring (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q) : Prop :=
  (∀ dart, colour (code.rotation dart) = colour dart) ∧
    (∀ dart, colour (code.pairing dart) ≠ colour dart)

instance (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q) :
    Decidable (ProperQColouring q code colour) := by
  unfold ProperQColouring
  infer_instance

/-- The number of proper `q`-colourings of the public plane map. -/
def planarQColouringCount (q : ℕ) (input : PlanarPottsInput) : ℕ :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if ProperQColouring q input.val colour then 1 else 0

/-- The edge factor at an arbitrary number of spin states. -/
noncomputable def planarPottsQEdgePolynomial
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) : Polynomial ℤ :=
  if colour (code.pairing dart) = colour dart then 1 + X else 1

/-- The `q`-state planar Potts spin polynomial, on the same rotation
system and edge representatives as the checked three-state source. -/
noncomputable def planarPottsQPolynomial
    (q : ℕ) (input : PlanarPottsInput) : Polynomial ℤ :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        planarPottsQEdgePolynomial q input.val colour dart
    else 0

theorem planarPottsQEdgePolynomial_eval_neg_one
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) :
    (planarPottsQEdgePolynomial q code colour dart).eval (-1) =
      if colour (code.pairing dart) = colour dart then 0 else 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp [planarPottsQEdgePolynomial, h]
  · simp [planarPottsQEdgePolynomial, h]

/-- Testing one dart per edge is equivalent to testing both darts. -/
theorem planarPottsEdgeRepresentatives_cover_q
    (q : ℕ) (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin q) :
    (∀ dart,
      colour (input.val.pairing dart) ≠ colour dart) ↔
    (∀ dart ∈ planarPottsEdgeRepresentatives input.val,
      colour (input.val.pairing dart) ≠ colour dart) := by
  constructor
  · intro h dart _
    exact h dart
  · intro h dart
    by_cases hlt : dart < input.val.pairing dart
    · exact h dart (by simp [planarPottsEdgeRepresentatives, hlt])
    · have hne : input.val.pairing dart ≠ dart :=
        input.property.1.2.2 dart
      have hreverse : input.val.pairing dart < dart :=
        lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hinv : input.val.pairing
          (input.val.pairing dart) = dart :=
        input.property.1.2.1 dart
      have hrep : input.val.pairing dart ∈
          planarPottsEdgeRepresentatives input.val := by
        simp [planarPottsEdgeRepresentatives, hinv, hreverse]
      have hpair := h (input.val.pairing dart) hrep
      rw [hinv] at hpair
      exact hpair.symm

/-- At edge weight `-1`, the `q`-state spin polynomial is exactly the
proper `q`-colouring count, including the cases `q = 0` and `q = 1`. -/
theorem planarPottsQPolynomial_eval_neg_one
    (q : ℕ) (input : PlanarPottsInput) :
    (planarPottsQPolynomial q input).eval (-1) =
      (planarQColouringCount q input : ℤ) := by
  classical
  have hedge (colour : Fin input.val.dartCount → Fin q) :
      (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsQEdgePolynomial q input.val colour dart).eval (-1) =
        if ∀ dart,
            colour (input.val.pairing dart) ≠ colour dart
        then 1 else 0 := by
    rw [eval_prod]
    simp only [planarPottsQEdgePolynomial_eval_neg_one]
    split_ifs with h
    · apply Finset.prod_eq_one
      intro dart hdart
      simp [h dart]
    · have hnot : ¬ ∀ dart ∈
          planarPottsEdgeRepresentatives input.val,
          colour (input.val.pairing dart) ≠ colour dart := by
        intro hrep
        exact h ((planarPottsEdgeRepresentatives_cover_q
          q input colour).mpr hrep)
      push Not at hnot
      obtain ⟨dart, hdart, heq⟩ := hnot
      apply Finset.prod_eq_zero hdart
      simp [heq]
  unfold planarPottsQPolynomial planarQColouringCount
  rw [eval_finsetSum]
  simp only [apply_ite, eval_zero, hedge]
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrotation :
      ∀ dart, colour (input.val.rotation dart) = colour dart
  · simp [hrotation, ProperQColouring]
  · simp [hrotation, ProperQColouring]

theorem planarPottsQEdgePolynomial_natDegree_le_one
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) :
    (planarPottsQEdgePolynomial q code colour dart).natDegree ≤ 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp only [planarPottsQEdgePolynomial, ite_eq_left h]
    have heq : (1 + X : Polynomial ℤ) = X + C (1 : ℤ) := by
      simp [add_comm]
    rw [heq]
    simpa only [map_one] using
      (le_of_eq (Polynomial.natDegree_X_add_C (1 : ℤ)))
  · simp [planarPottsQEdgePolynomial, h]

/-- The degree bound is the number of undirected edges, uniformly in
the number of colours. It gives a source-paid interpolation budget. -/
theorem planarPottsQPolynomial_natDegree_le
    (q : ℕ) (input : PlanarPottsInput) :
    (planarPottsQPolynomial q input).natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card := by
  classical
  let edges := planarPottsEdgeRepresentatives input.val
  let term (colour : Fin input.val.dartCount → Fin q) :
      Polynomial ℤ :=
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      ∏ dart ∈ edges,
        planarPottsQEdgePolynomial q input.val colour dart
    else 0
  have hterm (colour : Fin input.val.dartCount → Fin q) :
      (term colour).natDegree ≤ edges.card := by
    by_cases hrotation :
        ∀ dart, colour (input.val.rotation dart) = colour dart
    · simp only [term, ite_eq_left hrotation]
      calc
        (∏ dart ∈ edges,
            planarPottsQEdgePolynomial q input.val colour dart).natDegree ≤
          ∑ dart ∈ edges,
            (planarPottsQEdgePolynomial q input.val colour dart).natDegree :=
          Polynomial.natDegree_prod_le edges _
        _ ≤ ∑ _dart ∈ edges, 1 := by
          apply Finset.sum_le_sum
          intro dart _
          exact planarPottsQEdgePolynomial_natDegree_le_one
            q input.val colour dart
        _ = edges.card := by simp
    · simp [term, hrotation]
  have hsum (s : Finset (Fin input.val.dartCount → Fin q)) :
      (∑ colour ∈ s, term colour).natDegree ≤ edges.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert colour rest hnot ih =>
        rw [Finset.sum_insert hnot]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hterm colour) ih)
  simpa only [planarPottsQPolynomial, edges, term] using
    hsum Finset.univ

/-- Rational edge-weight evaluation of the `q`-state polynomial. -/
noncomputable def planarPottsQTemperatureValue
    (q : ℕ) (query : PlanarPottsInput × ℚ) : ℚ :=
  (planarPottsQPolynomial q query.1).eval₂
    (Int.castRingHom ℚ) query.2

/-- Natural-number responses at nonnegative integer edge weights. -/
def planarPottsQTemperatureCount
    (q : ℕ) (query : PlanarPottsInput × ℕ) : ℕ :=
  ∑ colour : Fin query.1.val.dartCount → Fin q,
    if ∀ dart,
        colour (query.1.val.rotation dart) = colour dart then
      ∏ dart ∈ planarPottsEdgeRepresentatives query.1.val,
        if colour (query.1.val.pairing dart) = colour dart
        then query.2 + 1 else 1
    else 0

theorem planarPottsQTemperatureValue_natCast
    (q : ℕ) (input : PlanarPottsInput) (weight : ℕ) :
    planarPottsQTemperatureValue q (input, (weight : ℚ)) =
      (planarPottsQTemperatureCount q (input, weight) : ℚ) := by
  classical
  unfold planarPottsQTemperatureValue
    planarPottsQTemperatureCount planarPottsQPolynomial
  rw [Polynomial.eval₂_finsetSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrotation :
      ∀ dart, colour (input.val.rotation dart) = colour dart
  · simp only [ite_eq_left hrotation]
    rw [Polynomial.eval₂_finsetProd, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro dart _
    by_cases hmono :
        colour (input.val.pairing dart) = colour dart
    · simp [planarPottsQEdgePolynomial, hmono, add_comm]
    · simp [planarPottsQEdgePolynomial, hmono]
  · simp [hrotation]

/-- A uniform answer bound for fixed `q` and nonnegative edge weight. -/
theorem planarPottsQTemperatureCount_le
    (q : ℕ) (input : PlanarPottsInput) (weight : ℕ) :
    planarPottsQTemperatureCount q (input, weight) ≤
      q ^ input.val.dartCount *
        (weight + 1) ^
          (planarPottsEdgeRepresentatives input.val).card := by
  classical
  unfold planarPottsQTemperatureCount
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      if ∀ dart,
          colour (input.val.rotation dart) = colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          if colour (input.val.pairing dart) = colour dart
          then weight + 1 else 1
      else 0) ≤
      ∑ _colour : Fin input.val.dartCount → Fin q,
        (weight + 1) ^
          (planarPottsEdgeRepresentatives input.val).card := by
      apply Finset.sum_le_sum
      intro colour _
      split_ifs
      · calc
          (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
              if colour (input.val.pairing dart) = colour dart
              then weight + 1 else 1) ≤
            ∏ _dart ∈ planarPottsEdgeRepresentatives input.val,
              (weight + 1) := by
                apply Finset.prod_le_prod
                intro dart _
                split_ifs <;> omega
          _ = (weight + 1) ^
              (planarPottsEdgeRepresentatives input.val).card := by
                simp
      · omega
    _ = q ^ input.val.dartCount *
          (weight + 1) ^
            (planarPottsEdgeRepresentatives input.val).card := by
      simp

/-- With `q` fixed and the interpolation index at most the edge
count, the exact natural response has a quadratic binary bound. -/
theorem planarPottsQTemperatureCount_sample_size_le
    (q : ℕ) (input : PlanarPottsInput)
    (index : Fin (planarPottsSampleCount input)) :
    Nat.size (planarPottsQTemperatureCount q (input, index.val)) ≤
      (q + input.val.dartCount) * input.val.dartCount + 1 := by
  let d := input.val.dartCount
  have hnodes :=
    planarPottsSampleCount_le_dartCount_succ input
  have hindex : index.val + 1 ≤ d + 1 := by
    have := index.isLt
    omega
  have hedges :
      (planarPottsEdgeRepresentatives input.val).card ≤ d := by
    have hsubset :
        planarPottsEdgeRepresentatives input.val ⊆
          (Finset.univ : Finset (Fin d)) :=
      Finset.subset_univ _
    simpa [d] using Finset.card_le_card hsubset
  have hbase : q * (index.val + 1) ≤ 2 ^ (q + d) := by
    have hq : q ≤ 2 ^ q := by
      have := Nat.lt_two_pow_self (n := q)
      omega
    have hd : d + 1 ≤ 2 ^ d := by
      have := Nat.lt_two_pow_self (n := d)
      omega
    calc
      q * (index.val + 1) ≤ q * (d + 1) :=
        Nat.mul_le_mul_left q hindex
      _ ≤ (2 ^ q) * (2 ^ d) :=
        Nat.mul_le_mul hq hd
      _ = 2 ^ (q + d) := by rw [pow_add]
  have hvalue :
      planarPottsQTemperatureCount q (input, index.val) ≤
        2 ^ ((q + d) * d) := by
    calc
      planarPottsQTemperatureCount q (input, index.val) ≤
          q ^ d * (index.val + 1) ^
            (planarPottsEdgeRepresentatives input.val).card :=
        planarPottsQTemperatureCount_le q input index.val
      _ ≤ q ^ d * (index.val + 1) ^ d := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) hedges
      _ = (q * (index.val + 1)) ^ d := by rw [mul_pow]
      _ ≤ (2 ^ (q + d)) ^ d :=
        Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((q + d) * d) := by rw [pow_mul]
  apply Nat.size_le.mpr
  have hpos : 0 < 2 ^ ((q + d) * d) :=
    pow_pos (by omega) _
  calc
    planarPottsQTemperatureCount q (input, index.val) ≤
        2 ^ ((q + d) * d) := hvalue
    _ < 2 ^ ((q + d) * d + 1) := by
      rw [pow_succ]
      omega

/-- Nonnegative integer samples for coefficient interpolation at fixed
`q`; the sample count depends only on the number of source edges. -/
def planarPottsQSampleAnswers
    (q : ℕ) (input : PlanarPottsInput) : List ℕ :=
  List.ofFn (fun index : Fin (planarPottsSampleCount input) =>
    planarPottsQTemperatureCount q (input, index.val))

/-- The framed transcript of all interpolation samples has a cubic
bound in dart count for each fixed `q`. -/
theorem planarPottsQSampleAnswers_encoded_length_le
    (q : ℕ) (input : PlanarPottsInput) :
    (encodeList encodeNat (planarPottsQSampleAnswers q input)).length ≤
      2 + (input.val.dartCount + 1) *
        (2 + (q + input.val.dartCount) * input.val.dartCount) := by
  let d := input.val.dartCount
  let M := 2 + (q + d) * d
  have hentry : ∀ answer ∈ planarPottsQSampleAnswers q input,
      1 + (encodeNat answer).length ≤ M := by
    intro answer hanswer
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hanswer
    have hsize :=
      planarPottsQTemperatureCount_sample_size_le q input index
    have henc :
        (encodeNat (planarPottsQTemperatureCount q
          (input, index.val))).length =
        Nat.size (planarPottsQTemperatureCount q
          (input, index.val)) := by
      simpa [encodeNat_length] using
        (Undec.Core.Holant.natBitEncoding_size_eq_natSize
          (planarPottsQTemperatureCount q (input, index.val)))
    dsimp [M, d]
    rw [henc]
    omega
  have hsum := List.sum_le_length_nsmul
    ((planarPottsQSampleAnswers q input).map fun answer =>
      1 + (encodeNat answer).length) M (by
        intro value hvalue
        obtain ⟨answer, hanswer, rfl⟩ := List.mem_map.mp hvalue
        exact hentry answer hanswer)
  have hcount := planarPottsSampleCount_le_dartCount_succ input
  rw [encodeList_length]
  have hsum' :
      ((planarPottsQSampleAnswers q input).map fun answer =>
        1 + (encodeNat answer).length).sum ≤
      (planarPottsQSampleAnswers q input).length * M := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  have hlength : (planarPottsQSampleAnswers q input).length =
      planarPottsSampleCount input := by
    simp [planarPottsQSampleAnswers]
  have hmul : planarPottsSampleCount input * M ≤
      (d + 1) * M :=
    Nat.mul_le_mul_right M hcount
  rw [hlength] at hsum'
  dsimp [M, d] at hsum' hmul ⊢
  omega

theorem planarPottsQPolynomial_three (input : PlanarPottsInput) :
    planarPottsQPolynomial 3 input = planarPottsPolynomial input := rfl

theorem planarQColouringCount_three (input : PlanarPottsInput) :
    planarQColouringCount 3 input =
      planarThreeColouringCount input := rfl

theorem planarPottsQTemperatureCount_three
    (query : PlanarPottsInput × ℕ) :
    planarPottsQTemperatureCount 3 query =
      planarPottsTemperatureCount query := rfl

theorem planarPottsQTemperatureValue_three
    (query : PlanarPottsInput × ℚ) :
    planarPottsQTemperatureValue 3 query =
      planarPottsTemperatureValue query := rfl

end Undec.Core.Holant.Problem
