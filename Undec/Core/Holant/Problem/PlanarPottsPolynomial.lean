module

public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Undec.Core.Holant.Reduction.FiniteInterpolation
public import Undec.Core.Holant.Complexity.Structured.VariableInterpolationArithmetic
public import Undec.Core.Holant.Complexity.Structured.RationalNaturalCast
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The spin polynomial of the named planar Potts source

Each undirected edge is represented by its numerically smaller dart.
For a rotation-invariant three-state assignment, a monochromatic edge
contributes `1 + X`; another edge contributes `1`. At `X = -1` the
polynomial counts proper three-colourings exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Polynomial

/-- Select one dart of each undirected edge. -/
def planarPottsEdgeRepresentatives (code : MapCode) :
    Finset (Fin code.dartCount) :=
  Finset.univ.filter (fun dart => dart < code.pairing dart)

theorem planarPottsEdgeRepresentatives_cover
    (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin 3) :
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

/-- The edge Boltzmann factor, represented by a polynomial in one
indeterminate edge weight. -/
noncomputable def planarPottsEdgePolynomial
    (code : MapCode)
    (colour : Fin code.dartCount → Fin 3)
    (dart : Fin code.dartCount) : Polynomial ℤ :=
  if colour (code.pairing dart) = colour dart then 1 + X else 1

/-- The three-state spin polynomial of a connected plane map. -/
noncomputable def planarPottsPolynomial (input : PlanarPottsInput) :
    Polynomial ℤ :=
  ∑ colour : Fin input.val.dartCount → Fin 3,
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        planarPottsEdgePolynomial input.val colour dart
    else 0

theorem planarPottsEdgePolynomial_eval_neg_one
    (code : MapCode)
    (colour : Fin code.dartCount → Fin 3)
    (dart : Fin code.dartCount) :
    (planarPottsEdgePolynomial code colour dart).eval (-1) =
      if colour (code.pairing dart) = colour dart then 0 else 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp [planarPottsEdgePolynomial, h]
  · simp [planarPottsEdgePolynomial, h]

theorem planarPottsPolynomial_eval_neg_one
    (input : PlanarPottsInput) :
    (planarPottsPolynomial input).eval (-1) =
      (planarThreeColouringCount input : ℤ) := by
  classical
  have hedge (colour : Fin input.val.dartCount → Fin 3) :
      (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsEdgePolynomial input.val colour dart).eval (-1) =
        if ∀ dart,
            colour (input.val.pairing dart) ≠ colour dart
        then 1 else 0 := by
    rw [eval_prod]
    simp only [planarPottsEdgePolynomial_eval_neg_one]
    split_ifs with h
    · apply Finset.prod_eq_one
      intro dart hdart
      simp [h dart]
    · have hnot : ¬ ∀ dart ∈
          planarPottsEdgeRepresentatives input.val,
          colour (input.val.pairing dart) ≠ colour dart := by
        intro hrep
        exact h ((planarPottsEdgeRepresentatives_cover
          input colour).mpr hrep)
      push Not at hnot
      obtain ⟨dart, hdart, heq⟩ := hnot
      apply Finset.prod_eq_zero hdart
      simp [heq]
  unfold planarPottsPolynomial planarThreeColouringCount
  rw [eval_finsetSum]
  simp only [apply_ite, eval_zero, hedge]
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrotation :
      ∀ dart, colour (input.val.rotation dart) = colour dart
  · simp [hrotation, ProperThreeColouring]
  · simp [hrotation, ProperThreeColouring]

/-- Each selected edge contributes at most one power of the weight. -/
theorem planarPottsEdgePolynomial_natDegree_le_one
    (code : MapCode)
    (colour : Fin code.dartCount → Fin 3)
    (dart : Fin code.dartCount) :
    (planarPottsEdgePolynomial code colour dart).natDegree ≤ 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp only [planarPottsEdgePolynomial, ite_eq_left h]
    have heq : (1 + X : Polynomial ℤ) = X + C (1 : ℤ) := by
      simp [add_comm]
    rw [heq]
    simpa only [map_one] using
      (le_of_eq (Polynomial.natDegree_X_add_C (1 : ℤ)))
  · simp [planarPottsEdgePolynomial, h]

/-- The spin polynomial has degree at most the number of represented
edges, hence at most the input's dart count. -/
theorem planarPottsPolynomial_natDegree_le
    (input : PlanarPottsInput) :
    (planarPottsPolynomial input).natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card := by
  classical
  let edges := planarPottsEdgeRepresentatives input.val
  let term (colour : Fin input.val.dartCount → Fin 3) :
      Polynomial ℤ :=
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      ∏ dart ∈ edges,
        planarPottsEdgePolynomial input.val colour dart
    else 0
  have hterm (colour : Fin input.val.dartCount → Fin 3) :
      (term colour).natDegree ≤ edges.card := by
    by_cases hrotation :
        ∀ dart, colour (input.val.rotation dart) = colour dart
    · simp only [term, ite_eq_left hrotation]
      calc
        (∏ dart ∈ edges,
            planarPottsEdgePolynomial input.val colour dart).natDegree ≤
          ∑ dart ∈ edges,
            (planarPottsEdgePolynomial input.val colour dart).natDegree :=
          Polynomial.natDegree_prod_le edges _
        _ ≤ ∑ _dart ∈ edges, 1 := by
          apply Finset.sum_le_sum
          intro dart _
          exact planarPottsEdgePolynomial_natDegree_le_one
            input.val colour dart
        _ = edges.card := by simp
    · simp [term, hrotation]
  have hsum (s : Finset (Fin input.val.dartCount → Fin 3)) :
      (∑ colour ∈ s, term colour).natDegree ≤ edges.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert colour rest hnot ih =>
        rw [Finset.sum_insert hnot]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hterm colour) ih)
  simpa only [planarPottsPolynomial, edges, term] using
    hsum Finset.univ

/-- One more than the polynomial's certified degree bound. -/
def planarPottsSampleCount (input : PlanarPottsInput) : ℕ :=
  (planarPottsEdgeRepresentatives input.val).card + 1

theorem planarPottsSampleCount_le_dartCount_succ
    (input : PlanarPottsInput) :
    planarPottsSampleCount input ≤ input.val.dartCount + 1 := by
  unfold planarPottsSampleCount
  have hsubset :
      planarPottsEdgeRepresentatives input.val ⊆
        (Finset.univ : Finset (Fin input.val.dartCount)) :=
    Finset.subset_univ _
  have hcard := Finset.card_le_card hsubset
  simpa using Nat.add_le_add_right hcard 1

/-- Exact three-state Potts spin sum at a rational edge weight. -/
noncomputable def planarPottsTemperatureValue
    (query : PlanarPottsInput × ℚ) : ℚ :=
  (planarPottsPolynomial query.1).eval₂
    (Int.castRingHom ℚ) query.2

/-- The same nonnegative-temperature spin sum as an ordinary natural
number, suitable for a counting-oracle response encoding. -/
def planarPottsTemperatureCount
    (query : PlanarPottsInput × ℕ) : ℕ :=
  ∑ colour : Fin query.1.val.dartCount → Fin 3,
    if ∀ dart,
        colour (query.1.val.rotation dart) = colour dart then
      ∏ dart ∈ planarPottsEdgeRepresentatives query.1.val,
        if colour (query.1.val.pairing dart) = colour dart
        then query.2 + 1 else 1
    else 0

theorem planarPottsTemperatureValue_natCast
    (input : PlanarPottsInput) (weight : ℕ) :
    planarPottsTemperatureValue (input, (weight : ℚ)) =
      (planarPottsTemperatureCount (input, weight) : ℚ) := by
  classical
  unfold planarPottsTemperatureValue
    planarPottsTemperatureCount planarPottsPolynomial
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
    · simp [planarPottsEdgePolynomial, hmono, add_comm]
    · simp [planarPottsEdgePolynomial, hmono]
  · simp [hrotation]

/-- A nonnegative-temperature spin sum is bounded by the number of
assignments times the largest weight per selected edge. -/
theorem planarPottsTemperatureCount_le
    (input : PlanarPottsInput) (weight : ℕ) :
    planarPottsTemperatureCount (input, weight) ≤
      3 ^ input.val.dartCount *
        (weight + 1) ^
          (planarPottsEdgeRepresentatives input.val).card := by
  classical
  unfold planarPottsTemperatureCount
  calc
    (∑ colour : Fin input.val.dartCount → Fin 3,
      if ∀ dart,
          colour (input.val.rotation dart) = colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          if colour (input.val.pairing dart) = colour dart
          then weight + 1 else 1
      else 0) ≤
      ∑ _colour : Fin input.val.dartCount → Fin 3,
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
    _ = 3 ^ input.val.dartCount *
          (weight + 1) ^
            (planarPottsEdgeRepresentatives input.val).card := by
      simp

/-- At a sampled weight the natural response has quadratic binary
length in the map's dart count. -/
theorem planarPottsTemperatureCount_sample_size_le
    (input : PlanarPottsInput)
    (index : Fin (planarPottsSampleCount input)) :
    Nat.size (planarPottsTemperatureCount (input, index.val)) ≤
      (input.val.dartCount + 2) * input.val.dartCount + 1 := by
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
  have hbase : 3 * (index.val + 1) ≤ 2 ^ (d + 2) := by
    have hd : d + 1 ≤ 2 ^ d := by
      have := Nat.lt_two_pow_self (n := d)
      omega
    calc
      3 * (index.val + 1) ≤ 3 * (d + 1) :=
        Nat.mul_le_mul_left 3 hindex
      _ ≤ 3 * 2 ^ d := Nat.mul_le_mul_left 3 hd
      _ ≤ 4 * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) (by omega)
      _ = 2 ^ (d + 2) := by
        rw [pow_add]
        norm_num [mul_comm]
  have hvalue :
      planarPottsTemperatureCount (input, index.val) ≤
        2 ^ ((d + 2) * d) := by
    calc
      planarPottsTemperatureCount (input, index.val) ≤
          3 ^ d * (index.val + 1) ^
            (planarPottsEdgeRepresentatives input.val).card :=
        planarPottsTemperatureCount_le input index.val
      _ ≤ 3 ^ d * (index.val + 1) ^ d := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) hedges
      _ = (3 * (index.val + 1)) ^ d := by
        rw [mul_pow]
      _ ≤ (2 ^ (d + 2)) ^ d :=
        Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((d + 2) * d) := by
        rw [pow_mul]
  apply Nat.size_le.mpr
  have hpos : 0 < 2 ^ ((d + 2) * d) :=
    pow_pos (by omega) _
  calc
    planarPottsTemperatureCount (input, index.val) ≤
        2 ^ ((d + 2) * d) := hvalue
    _ < 2 ^ ((d + 2) * d + 1) := by
      rw [pow_succ]
      omega

/-- The ordered nonnegative-temperature responses used by interpolation. -/
def planarPottsSampleAnswers (input : PlanarPottsInput) : List ℕ :=
  List.ofFn (fun index : Fin (planarPottsSampleCount input) =>
    planarPottsTemperatureCount (input, index.val))

/-- The complete public answer transcript has cubic length in the number
of darts. This includes all framing bits and every sample response. -/
theorem planarPottsSampleAnswers_encoded_length_le
    (input : PlanarPottsInput) :
    (encodeList encodeNat (planarPottsSampleAnswers input)).length ≤
      2 + (input.val.dartCount + 1) *
        (2 + (input.val.dartCount + 2) * input.val.dartCount) := by
  let d := input.val.dartCount
  let M := 2 + (d + 2) * d
  have hentry : ∀ answer ∈ planarPottsSampleAnswers input,
      1 + (encodeNat answer).length ≤ M := by
    intro answer hanswer
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hanswer
    have hsize := planarPottsTemperatureCount_sample_size_le input index
    have henc :
        (encodeNat (planarPottsTemperatureCount
          (input, index.val))).length =
        Nat.size (planarPottsTemperatureCount
          (input, index.val)) := by
      simpa [encodeNat_length] using
        (Undec.Core.Holant.natBitEncoding_size_eq_natSize
          (planarPottsTemperatureCount (input, index.val)))
    dsimp [M, d]
    rw [henc]
    omega
  have hsum := List.sum_le_length_nsmul
    ((planarPottsSampleAnswers input).map fun answer =>
      1 + (encodeNat answer).length) M (by
        intro value hvalue
        obtain ⟨answer, hanswer, rfl⟩ := List.mem_map.mp hvalue
        exact hentry answer hanswer)
  have hcount := planarPottsSampleCount_le_dartCount_succ input
  rw [encodeList_length]
  have hsum' :
      ((planarPottsSampleAnswers input).map fun answer =>
        1 + (encodeNat answer).length).sum ≤
      (planarPottsSampleAnswers input).length * M := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  have hlength : (planarPottsSampleAnswers input).length =
      planarPottsSampleCount input := by
    simp [planarPottsSampleAnswers]
  have hmul : planarPottsSampleCount input * M ≤
      (d + 1) * M :=
    Nat.mul_le_mul_right M hcount
  rw [hlength] at hsum'
  dsimp [M, d] at hsum' hmul ⊢
  omega

/-- An explicit cubic polynomial bounds the sample answer transcript in
the public source word length. -/
theorem planarPottsSampleAnswers_public_lengthBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList encodeNat
        (planarPottsSampleAnswers input)).length ≤
      bound.eval (encodePlanarPottsInput input).length := by
  let bound : Polynomial ℕ :=
    Polynomial.C 2 +
      (Polynomial.X + Polynomial.C 1) *
        (Polynomial.C 2 +
          (Polynomial.X + Polynomial.C 2) * Polynomial.X)
  refine ⟨bound, ?_⟩
  intro input
  calc
    (encodeList encodeNat
      (planarPottsSampleAnswers input)).length ≤
        bound.eval input.val.dartCount := by
          simpa [bound] using
            planarPottsSampleAnswers_encoded_length_le input
    _ ≤ bound.eval (encodePlanarPottsInput input).length :=
      (Undec.Core.Holant.Complexity.polynomial_eval_mono bound)
        (dartCount_le_encodePlanarPottsInput_length input)

theorem planarPottsTemperatureValue_eq_coefficients
    (input : PlanarPottsInput) (weight : ℚ) :
    planarPottsTemperatureValue (input, weight) =
      ∑ j : Fin (planarPottsSampleCount input),
        ((planarPottsPolynomial input).coeff j.val : ℤ) *
          weight ^ j.val := by
  have hdegree :
      (planarPottsPolynomial input).natDegree <
        planarPottsSampleCount input :=
    Nat.lt_succ_of_le
      (planarPottsPolynomial_natDegree_le input)
  unfold planarPottsTemperatureValue
  rw [Polynomial.eval₂_eq_sum_range'
    (Int.castRingHom ℚ) hdegree weight]
  exact (Fin.sum_univ_eq_sum_range
    (fun i =>
      ((planarPottsPolynomial input).coeff i : ℤ) *
        weight ^ i)
    (planarPottsSampleCount input)).symm

theorem planarPottsTemperatureValue_neg_one
    (input : PlanarPottsInput) :
    planarPottsTemperatureValue (input, -1) =
      (planarThreeColouringCount input : ℚ) := by
  unfold planarPottsTemperatureValue
  have heval := Polynomial.eval₂_at_intCast
    (p := planarPottsPolynomial input)
    (Int.castRingHom ℚ) (-1)
  norm_num at heval ⊢
  rw [heval, planarPottsPolynomial_eval_neg_one]
  norm_cast

/-- The anchor count is the Lagrange sum at any number of distinct
nonnegative-integer temperatures exceeding the spin polynomial's degree. -/
theorem planarThreeColouring_lagrangeFormula_atCount
    (input : PlanarPottsInput) (sampleCount : ℕ)
    (hcount : (planarPottsEdgeRepresentatives input.val).card <
      sampleCount) :
    (planarThreeColouringCount input : ℚ) =
      ∑ i : Fin sampleCount,
        planarPottsTemperatureValue (input, (i.val : ℚ)) *
          ∏ j ∈ (Finset.univ :
              Finset (Fin sampleCount)).erase i,
            ((-1 : ℚ) - (j.val : ℚ)) /
              ((i.val : ℚ) - (j.val : ℚ)) := by
  let p : Polynomial ℚ :=
    (planarPottsPolynomial input).map (Int.castRingHom ℚ)
  have hnat : p.natDegree < sampleCount := by
    exact (Polynomial.natDegree_map_le).trans_lt
      ((planarPottsPolynomial_natDegree_le input).trans_lt hcount)
  have hdegree : p.degree < sampleCount :=
    (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr hnat)
  have hformula := lagrange_eval_of_degree_lt
    (consecutiveNodes ℚ sampleCount)
    (consecutiveNodes_injective ℚ
      sampleCount)
    p hdegree (-1)
  have hleft : p.eval (-1) =
      (planarThreeColouringCount input : ℚ) := by
    simpa [p, planarPottsTemperatureValue,
      Polynomial.eval_map] using
      (planarPottsTemperatureValue_neg_one input)
  have hnode (i : Fin sampleCount) :
      p.eval (i.val : ℚ) =
        planarPottsTemperatureValue (input, (i.val : ℚ)) := by
    simp [p, planarPottsTemperatureValue, Polynomial.eval_map]
  simpa only [hleft, hnode, consecutiveNodes] using hformula

/-- The shortest consecutive sample list certified by the edge degree
bound. Its Lagrange expression is the recovery machine specification. -/
theorem planarThreeColouring_lagrangeFormula
    (input : PlanarPottsInput) :
    (planarThreeColouringCount input : ℚ) =
      ∑ i : Fin (planarPottsSampleCount input),
        planarPottsTemperatureValue (input, (i.val : ℚ)) *
          ∏ j ∈ (Finset.univ :
              Finset (Fin (planarPottsSampleCount input))).erase i,
            ((-1 : ℚ) - (j.val : ℚ)) /
              ((i.val : ℚ) - (j.val : ℚ)) := by
  exact planarThreeColouring_lagrangeFormula_atCount input
    (planarPottsSampleCount input)
    (by exact Nat.lt_succ_self _)

/-- Algebraic finite-query reduction from planar three-colouring to
the three-state Potts temperature oracle at the consecutive nonnegative
integer weights. This does not yet compile planar Holant queries or a
variable-size recovery machine. -/
noncomputable def planarThreeColouringToPottsTemperature :
    FiniteQuery
      (fun input : PlanarPottsInput =>
        (planarThreeColouringCount input : ℚ))
      planarPottsTemperatureValue := by
  let reduction := variableEvaluationFiniteQuery
    (F := ℚ)
    planarPottsSampleCount
    (fun input => consecutiveNodes ℚ (planarPottsSampleCount input))
    (fun input => consecutiveNodes_injective ℚ
      (planarPottsSampleCount input))
    (fun input j =>
      ((planarPottsPolynomial input).coeff j.val : ℤ))
    planarPottsTemperatureValue
    (fun input j => (input, (j.val : ℚ)))
    (by
      intro input j
      exact planarPottsTemperatureValue_eq_coefficients
        input j.val)
    (fun _ => -1)
  exact {
    queries := reduction.queries
    recover := reduction.recover
    correct := by
      intro input
      rw [reduction.correct]
      exact (planarPottsTemperatureValue_eq_coefficients
        input (-1)).symm.trans
          (planarPottsTemperatureValue_neg_one input)
  }

theorem planarThreeColouringToPottsTemperature_queryCount
    (input : PlanarPottsInput) :
    (planarThreeColouringToPottsTemperature.queries input).length =
      planarPottsSampleCount input :=
  List.length_ofFn

/-- The same semantic reduction with recovery written solely as rational
products and a rational sum. This is the expression to compile into the
standard TM2 model. -/
noncomputable def planarThreeColouringToPottsTemperatureLagrange :
    FiniteQuery
      (fun input : PlanarPottsInput =>
        (planarThreeColouringCount input : ℚ))
      planarPottsTemperatureValue where
  queries input :=
    List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
      (input, (i.val : ℚ)))
  recover input answers :=
    ∑ i : Fin (planarPottsSampleCount input),
      answers.getD i.val 0 *
        ∏ j ∈ (Finset.univ :
            Finset (Fin (planarPottsSampleCount input))).erase i,
          ((-1 : ℚ) - (j.val : ℚ)) /
            ((i.val : ℚ) - (j.val : ℚ))
  correct input := by
    have hanswer (i : Fin (planarPottsSampleCount input)) :
        ((List.ofFn (fun j : Fin (planarPottsSampleCount input) =>
          (input, (j.val : ℚ)))).map
            planarPottsTemperatureValue).getD i.val 0 =
          planarPottsTemperatureValue (input, (i.val : ℚ)) := by
      rw [List.map_ofFn]
      simp only [Function.comp_def]
      have hi : i.val <
          (List.ofFn (fun j : Fin (planarPottsSampleCount input) =>
            planarPottsTemperatureValue (input, (j.val : ℚ)))).length := by
        simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    simp_rw [hanswer]
    exact (planarThreeColouring_lagrangeFormula input).symm

/-- Semantic Potts interpolation whose recovery is the actual standard
TM2 polynomial-time rational-list program. Its query compiler and the
translation of each temperature query to a legal Holant palette remain
separate obligations. -/
noncomputable def planarThreeColouringToPottsTemperatureCompiledRecovery :
    FiniteQuery
      (fun input : PlanarPottsInput =>
        (planarThreeColouringCount input : ℚ))
      planarPottsTemperatureValue where
  queries input :=
    List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
      (input, (i.val : ℚ)))
  recover _ answers := lagrangeNegOneRecovery.run answers
  correct input := by
    let answers :=
      (List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
        (input, (i.val : ℚ)))).map
          planarPottsTemperatureValue
    change lagrangeNegOneRecovery.run answers =
      (planarThreeColouringCount input : ℚ)
    rw [lagrangeNegOneRecovery_run_finset]
    have hanswer (i : Fin (planarPottsSampleCount input)) :
        answers.getD i.val 0 =
          planarPottsTemperatureValue (input, (i.val : ℚ)) := by
      unfold answers
      rw [List.map_ofFn]
      simp only [Function.comp_def]
      have hi : i.val <
          (List.ofFn (fun j : Fin (planarPottsSampleCount input) =>
            planarPottsTemperatureValue (input, (j.val : ℚ)))).length := by
        simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    have hlength : answers.length =
        planarPottsSampleCount input := by
      simp [answers]
    rw [hlength]
    simp_rw [hanswer]
    exact (planarThreeColouring_lagrangeFormula input).symm

/-- Recover the natural counting answer from the rational interpolation
machine. The rational result is an integer on correct oracle answers. -/
noncomputable def planarPottsNaturalRecovery :
    Program (List ℚ) ℕ
      (listBitEncoding ratBitEncoding) natBitEncoding :=
  rationalNumeratorToNatural.comp lagrangeNegOneRecovery

@[simp] theorem planarPottsNaturalRecovery_run
    (answers : List ℚ) :
    planarPottsNaturalRecovery.run answers =
      (lagrangeNegOneRecovery.run answers).num.toNat :=
  rfl

/-- A natural-valued exact reduction with fully compiled answer-list
recovery. Query generation and palette realization are still separate. -/
noncomputable def planarThreeColouringToPottsTemperatureNatural :
    FiniteQuery planarThreeColouringCount
      planarPottsTemperatureValue where
  queries input :=
    List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
      (input, (i.val : ℚ)))
  recover _ answers := planarPottsNaturalRecovery.run answers
  correct input := by
    have h :=
      planarThreeColouringToPottsTemperatureCompiledRecovery.correct input
    change lagrangeNegOneRecovery.run
        ((List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, (i.val : ℚ)))).map
            planarPottsTemperatureValue) =
      (planarThreeColouringCount input : ℚ) at h
    change planarPottsNaturalRecovery.run
        ((List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, (i.val : ℚ)))).map
            planarPottsTemperatureValue) =
      planarThreeColouringCount input
    rw [planarPottsNaturalRecovery_run, h]
    exact rationalNumeratorToNatural_natCast
      (planarThreeColouringCount input)

/-- Convert a list of natural Potts-temperature answers to rational
coordinates and run the certified interpolation recovery. -/
noncomputable def planarPottsNaturalAnswerRecovery :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding) natBitEncoding :=
  planarPottsNaturalRecovery.comp
    (mapFramedList naturalToRational)

@[simp] theorem planarPottsNaturalAnswerRecovery_run
    (answers : List ℕ) :
    planarPottsNaturalAnswerRecovery.run answers =
      planarPottsNaturalRecovery.run
        (answers.map fun answer : ℕ => (answer : ℚ)) := by
  change planarPottsNaturalRecovery.run
      ((mapFramedList naturalToRational).run answers) = _
  rw [mapFramedList_run]
  rfl

/-- The named three-colouring source semantically reduces to the
nonnegative-temperature natural Potts spin sum, using a complete
standard TM2 polynomial-time recovery machine. -/
noncomputable def planarThreeColouringToNaturalPottsTemperature :
    FiniteQuery planarThreeColouringCount
      planarPottsTemperatureCount where
  queries input :=
    List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
      (input, i.val))
  recover _ answers :=
    planarPottsNaturalAnswerRecovery.run answers
  correct input := by
    have h :=
      planarThreeColouringToPottsTemperatureNatural.correct input
    change planarPottsNaturalRecovery.run
        ((List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, (i.val : ℚ)))).map
            planarPottsTemperatureValue) =
      planarThreeColouringCount input at h
    have hanswers :
        ((List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, i.val))).map
            planarPottsTemperatureCount).map
              (fun answer : ℕ => (answer : ℚ)) =
        (List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, (i.val : ℚ)))).map
            planarPottsTemperatureValue := by
      simp only [List.map_ofFn]
      congr 1
      funext i
      exact (planarPottsTemperatureValue_natCast
        input i.val).symm
    change planarPottsNaturalAnswerRecovery.run
        ((List.ofFn (fun i : Fin (planarPottsSampleCount input) =>
          (input, i.val))).map
            planarPottsTemperatureCount) =
      planarThreeColouringCount input
    rw [planarPottsNaturalAnswerRecovery_run, hanswers]
    exact h

/-- A denser sample schedule uses one sample per bit of the public map
word, plus one. It pays for every generated query by a physical input bit,
while still exceeding the polynomial's edge degree. -/
def planarPottsWordSampleCount (input : PlanarPottsInput) : ℕ :=
  3 * (encodePlanarPottsInput input).length + 1

theorem planarPottsEdgeCount_lt_wordSampleCount
    (input : PlanarPottsInput) :
    (planarPottsEdgeRepresentatives input.val).card <
      planarPottsWordSampleCount input := by
  have hcard :
      (planarPottsEdgeRepresentatives input.val).card ≤
        input.val.dartCount := by
    have hsubset := Finset.subset_univ
      (planarPottsEdgeRepresentatives input.val)
    simpa using Finset.card_le_card hsubset
  have hword := dartCount_le_encodePlanarPottsInput_length input
  unfold planarPottsWordSampleCount
  omega

/-- Every response on the input-paid schedule has quadratic binary size
in the public source word length. -/
theorem planarPottsTemperatureCount_word_sample_size_le
    (input : PlanarPottsInput)
    (index : Fin (planarPottsWordSampleCount input)) :
    Nat.size (planarPottsTemperatureCount (input, index.val)) ≤
      ((encodePlanarPottsInput input).length + 4) *
        (encodePlanarPottsInput input).length + 1 := by
  let N := (encodePlanarPottsInput input).length
  have hd : input.val.dartCount ≤ N :=
    dartCount_le_encodePlanarPottsInput_length input
  have he :
      (planarPottsEdgeRepresentatives input.val).card ≤ N := by
    have hsubset := Finset.subset_univ
      (planarPottsEdgeRepresentatives input.val)
    have hcard :
        (planarPottsEdgeRepresentatives input.val).card ≤
          input.val.dartCount := by
      simpa using Finset.card_le_card hsubset
    exact hcard.trans hd
  have hi : index.val + 1 ≤ 3 * N + 1 := by
    have := index.isLt
    unfold planarPottsWordSampleCount at this
    omega
  have hbase : 3 * (index.val + 1) ≤ 2 ^ (N + 4) := by
    have hN : N + 1 ≤ 2 ^ N := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    calc
      3 * (index.val + 1) ≤ 3 * (3 * N + 1) :=
        Nat.mul_le_mul_left 3 hi
      _ ≤ 12 * (N + 1) := by omega
      _ ≤ 12 * 2 ^ N := Nat.mul_le_mul_left 12 hN
      _ ≤ 16 * 2 ^ N :=
        Nat.mul_le_mul_right (2 ^ N) (by omega)
      _ = 2 ^ (N + 4) := by
        rw [pow_add]
        norm_num [mul_comm]
  have hvalue :
      planarPottsTemperatureCount (input, index.val) ≤
        2 ^ ((N + 4) * N) := by
    calc
      planarPottsTemperatureCount (input, index.val) ≤
          3 ^ input.val.dartCount * (index.val + 1) ^
            (planarPottsEdgeRepresentatives input.val).card :=
        planarPottsTemperatureCount_le input index.val
      _ ≤ 3 ^ N * (index.val + 1) ^ N := by
        exact Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hd)
          (Nat.pow_le_pow_right (by omega) he)
      _ = (3 * (index.val + 1)) ^ N := by
        rw [mul_pow]
      _ ≤ (2 ^ (N + 4)) ^ N :=
        Nat.pow_le_pow_left hbase N
      _ = 2 ^ ((N + 4) * N) := by
        rw [pow_mul]
  apply Nat.size_le.mpr
  have hpos : 0 < 2 ^ ((N + 4) * N) :=
    pow_pos (by omega) _
  calc
    planarPottsTemperatureCount (input, index.val) ≤
        2 ^ ((N + 4) * N) := hvalue
    _ < 2 ^ ((N + 4) * N + 1) := by
      rw [pow_succ]
      omega

def planarPottsWordSampleAnswers
    (input : PlanarPottsInput) : List ℕ :=
  List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
    planarPottsTemperatureCount (input, index.val))

/-- The complete input-paid response transcript has cubic public length. -/
theorem planarPottsWordSampleAnswers_public_lengthBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList encodeNat
        (planarPottsWordSampleAnswers input)).length ≤
      bound.eval (encodePlanarPottsInput input).length := by
  let bound : Polynomial ℕ :=
    Polynomial.C 2 +
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) *
        (Polynomial.C 2 +
          (Polynomial.X + Polynomial.C 4) * Polynomial.X)
  refine ⟨bound, ?_⟩
  intro input
  let N := (encodePlanarPottsInput input).length
  let M := 2 + (N + 4) * N
  have hentry : ∀ answer ∈ planarPottsWordSampleAnswers input,
      1 + (encodeNat answer).length ≤ M := by
    intro answer hanswer
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hanswer
    have hsize :=
      planarPottsTemperatureCount_word_sample_size_le input index
    have henc :
        (encodeNat (planarPottsTemperatureCount
          (input, index.val))).length =
        Nat.size (planarPottsTemperatureCount
          (input, index.val)) := by
      simpa [encodeNat_length] using
        (Undec.Core.Holant.natBitEncoding_size_eq_natSize
          (planarPottsTemperatureCount (input, index.val)))
    dsimp [M, N]
    rw [henc]
    omega
  have hsum := List.sum_le_length_nsmul
    ((planarPottsWordSampleAnswers input).map fun answer =>
      1 + (encodeNat answer).length) M (by
        intro value hvalue
        obtain ⟨answer, hanswer, rfl⟩ := List.mem_map.mp hvalue
        exact hentry answer hanswer)
  have hsum' :
      ((planarPottsWordSampleAnswers input).map fun answer =>
        1 + (encodeNat answer).length).sum ≤
      (planarPottsWordSampleAnswers input).length * M := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  have hlength : (planarPottsWordSampleAnswers input).length =
      3 * N + 1 := by
    simp [planarPottsWordSampleAnswers,
      planarPottsWordSampleCount, N]
  rw [encodeList_length]
  rw [hlength] at hsum'
  dsimp [M, N] at hsum' ⊢
  simpa [bound] using Nat.add_le_add_left hsum' 2

/-- Natural-valued semantic interpolation with the input-paid schedule.
Its recovery is the same exact polynomial-time TM2 program as for the
shorter edge-count schedule. -/
noncomputable def planarThreeColouringToNaturalPottsTemperatureWord :
    FiniteQuery planarThreeColouringCount
      planarPottsTemperatureCount where
  queries input :=
    List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
      (input, i.val))
  recover _ answers :=
    planarPottsNaturalAnswerRecovery.run answers
  correct input := by
    let answers :=
      (List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
        (input, i.val))).map planarPottsTemperatureCount
    change planarPottsNaturalAnswerRecovery.run answers =
      planarThreeColouringCount input
    rw [planarPottsNaturalAnswerRecovery_run,
      planarPottsNaturalRecovery_run,
      lagrangeNegOneRecovery_run_finset]
    have hlength : answers.length =
        planarPottsWordSampleCount input := by
      simp [answers]
    rw [List.length_map, hlength]
    have hanswer (i : Fin (planarPottsWordSampleCount input)) :
        (answers.map fun answer : ℕ => (answer : ℚ)).getD i.val 0 =
          planarPottsTemperatureValue (input, (i.val : ℚ)) := by
      unfold answers
      rw [List.map_map, List.map_ofFn]
      simp only [Function.comp_def]
      have hi : i.val <
          (List.ofFn (fun j : Fin (planarPottsWordSampleCount input) =>
            (planarPottsTemperatureCount (input, j.val) : ℚ))).length := by
        simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
      exact (planarPottsTemperatureValue_natCast input i.val).symm
    simp_rw [hanswer]
    rw [← planarThreeColouring_lagrangeFormula_atCount input
      (planarPottsWordSampleCount input)
      (planarPottsEdgeCount_lt_wordSampleCount input)]
    exact rationalNumeratorToNatural_natCast
      (planarThreeColouringCount input)

/-- The same nonnegative-temperature count viewed in `ℚ`. Rational
oracle words admit a certified public list parser, while the exact values
remain natural and inherit the preceding response-size bound. -/
def planarPottsRationalTemperatureCount
    (query : PlanarPottsInput × ℕ) : ℚ :=
  (planarPottsTemperatureCount query : ℚ)

theorem encodeRat_natCast_length (value : ℕ) :
    (encodeRat (value : ℚ)).length =
      (encodeNat value).length + 5 := by
  have hone : (encodeNat 1).length = 1 := rfl
  simp [encodeRat_length, encodeInt_length,
    Rat.num_natCast, Rat.den_natCast, hone]
  omega

theorem encodeRat_natCastList_length (values : List ℕ) :
    (encodeList encodeRat
      (values.map (fun value : ℕ => (value : ℚ)))).length =
      (encodeList encodeNat values).length + 5 * values.length := by
  induction values with
  | nil => simp [encodeList_length]
  | cons value values ih =>
      rw [List.map_cons,
        encodeList_length_cons, encodeList_length_cons,
        encodeRat_natCast_length, ih]
      simp
      omega

/-- Input-paid interpolation with rational oracle answers and a natural
source count. The recovery machine is already the complete canonical
rational-list-to-natural program. -/
noncomputable def planarThreeColouringToRationalPottsTemperatureWord :
    FiniteQuery planarThreeColouringCount
      planarPottsRationalTemperatureCount where
  queries input :=
    planarThreeColouringToNaturalPottsTemperatureWord.queries input
  recover _ answers := planarPottsNaturalRecovery.run answers
  correct input := by
    let answers :=
      (List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
        (input, i.val))).map planarPottsRationalTemperatureCount
    change planarPottsNaturalRecovery.run answers =
      planarThreeColouringCount input
    rw [planarPottsNaturalRecovery_run,
      lagrangeNegOneRecovery_run_finset]
    have hlength : answers.length =
        planarPottsWordSampleCount input := by
      simp [answers]
    rw [hlength]
    have hanswer (i : Fin (planarPottsWordSampleCount input)) :
        answers.getD i.val 0 =
          planarPottsTemperatureValue (input, (i.val : ℚ)) := by
      unfold answers
      rw [List.map_ofFn]
      simp only [Function.comp_def]
      have hi : i.val <
          (List.ofFn (fun j : Fin (planarPottsWordSampleCount input) =>
            planarPottsRationalTemperatureCount (input, j.val))).length := by
        simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
      exact (planarPottsTemperatureValue_natCast input i.val).symm
    simp_rw [hanswer]
    rw [← planarThreeColouring_lagrangeFormula_atCount input
      (planarPottsWordSampleCount input)
      (planarPottsEdgeCount_lt_wordSampleCount input)]
    exact rationalNumeratorToNatural_natCast
      (planarThreeColouringCount input)

end Undec.Core.Holant.Problem
