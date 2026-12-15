module

public import Undec.Core.Holant.Problem.PlanarPottsDiagonalFullRankDigit
public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Bridge.ChallengeEncoding
public import Mathlib.Tactic

/-!
# Canonical signed-coefficient words for the diagonal curve oracle

The output value is the whole integer polynomial `T_G(t,t)`. This
module fixes its coefficient-list answer and begins the explicit
response-length estimate. It makes no claim about a fixed scalar point.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open EdgeOccurrenceGraph

/-- Canonical low-to-high coefficient vector, including `[0]` for zero. -/
def diagonalCurveCoefficients (polynomial : Polynomial ℤ) : List ℤ :=
  List.ofFn (fun index : Fin (polynomial.natDegree + 1) =>
    polynomial.coeff index.val)

@[simp] theorem diagonalCurveCoefficients_length
    (polynomial : Polynomial ℤ) :
    (diagonalCurveCoefficients polynomial).length =
      polynomial.natDegree + 1 := by
  simp [diagonalCurveCoefficients]

theorem diagonalCurveCoefficients_getElem
    (polynomial : Polynomial ℤ) (index : ℕ)
    (hindex : index < polynomial.natDegree + 1) :
    (diagonalCurveCoefficients polynomial)[index]'(by
      simpa using hindex) = polynomial.coeff index := by
  simp only [diagonalCurveCoefficients, List.getElem_ofFn]

theorem diagonalCurveCoefficients_injective :
    Function.Injective diagonalCurveCoefficients := by
  intro first second heq
  have hdegree : first.natDegree = second.natDegree := by
    have hlength := congrArg List.length heq
    simp only [diagonalCurveCoefficients_length] at hlength
    omega
  apply Polynomial.ext
  intro index
  by_cases hindex : index < first.natDegree + 1
  · have hsecond : index < second.natDegree + 1 := by
      rw [← hdegree]
      exact hindex
    have hget := congrArg
      (fun values : List ℤ => values[index]?.getD 0) heq
    have hfirstLen : index <
        (diagonalCurveCoefficients first).length := by simpa using hindex
    have hsecondLen : index <
        (diagonalCurveCoefficients second).length := by simpa using hsecond
    simp only [List.getElem?_eq_getElem hfirstLen,
      List.getElem?_eq_getElem hsecondLen,
      Option.getD_some] at hget
    rw [diagonalCurveCoefficients_getElem first index hindex,
      diagonalCurveCoefficients_getElem second index hsecond] at hget
    exact hget
  · have hfirst : first.natDegree < index := by omega
    have hsecond : second.natDegree < index := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hfirst,
      Polynomial.coeff_eq_zero_of_natDegree_lt hsecond]

/-- The curve answer word exposes the canonical framed integer-list
bits as statement alphabet symbols. Structured TM2 clients can consume
the framing directly, without a second signed-atom parser. -/
def encodeDiagonalCurve (polynomial : Polynomial ℤ) : List Alphabet :=
  encodeBits ((listBitEncoding intBitEncoding).encode
    (diagonalCurveCoefficients polynomial))

theorem encodeDiagonalCurve_injective :
    Function.Injective encodeDiagonalCurve := by
  intro first second heq
  apply diagonalCurveCoefficients_injective
  exact (listBitEncoding intBitEncoding).encode_injective
    (encodeBits_injective heq)

theorem edgeOccurrenceDiagonalRankPolynomial_natDegree_le
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) :
    (edgeOccurrenceDiagonalRankPolynomial graph).natDegree ≤
      2 * Fintype.card E := by
  classical
  unfold edgeOccurrenceDiagonalRankPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro selected _
  have hfull : graph.graphicRank Finset.univ ≤ Fintype.card E := by
    simpa using graph.graphicRank_le_selectedCard Finset.univ
  have hselected : selected.card ≤ Fintype.card E :=
    Finset.card_le_univ selected
  calc
    ((X - C (1 : ℤ)) ^
      (graph.graphicRank Finset.univ + selected.card -
        2 * graph.graphicRank selected)).natDegree ≤
        graph.graphicRank Finset.univ + selected.card -
          2 * graph.graphicRank selected := by
      have hpow := Polynomial.natDegree_pow_le
        (p := (X - C (1 : ℤ)))
        (n := graph.graphicRank Finset.univ + selected.card -
          2 * graph.graphicRank selected)
      rw [natDegree_X_sub_C, mul_one] at hpow
      exact hpow
    _ ≤ 2 * Fintype.card E := by omega

private theorem abs_coeff_X_sub_C_one_pow_le
    (exponent index : ℕ) :
    |(((X - C (1 : ℤ)) ^ exponent : Polynomial ℤ).coeff index)| ≤
      (2 ^ exponent : ℤ) := by
  have hchoose := Nat.choose_le_two_pow exponent index
  rw [show (X - C (1 : ℤ) : Polynomial ℤ) =
      X + C (-1 : ℤ) by simp [map_neg, sub_eq_add_neg]]
  rw [coeff_X_add_C_pow]
  simpa [abs_mul, abs_pow] using
    (show ((exponent.choose index : ℕ) : ℤ) ≤
      (2 ^ exponent : ℤ) by exact_mod_cast hchoose)

/-- Every integer coefficient of the whole diagonal rank polynomial
has at most `3M+2` binary digits for `M` edge occurrences. -/
theorem edgeOccurrenceDiagonalRankPolynomial_coeff_abs_le
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (index : ℕ) :
    |(edgeOccurrenceDiagonalRankPolynomial graph).coeff index| ≤
      (2 ^ (3 * Fintype.card E) : ℤ) := by
  classical
  let M := Fintype.card E
  have hterm (selected : Finset E) :
      |(((X - C (1 : ℤ)) ^
        (graph.graphicRank Finset.univ + selected.card -
          2 * graph.graphicRank selected) : Polynomial ℤ).coeff index)| ≤
        (2 ^ (2 * M) : ℤ) := by
    have hfull : graph.graphicRank Finset.univ ≤ M := by
      simpa [M] using graph.graphicRank_le_selectedCard Finset.univ
    have hselected : selected.card ≤ M := by
      exact Finset.card_le_univ selected
    have hexp : graph.graphicRank Finset.univ + selected.card -
        2 * graph.graphicRank selected ≤ 2 * M := by omega
    exact (abs_coeff_X_sub_C_one_pow_le _ index).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hexp)
  unfold edgeOccurrenceDiagonalRankPolynomial
  rw [Polynomial.finsetSum_coeff]
  calc
    |∑ selected : Finset E,
        (((X - C (1 : ℤ)) ^
          (graph.graphicRank Finset.univ + selected.card -
            2 * graph.graphicRank selected) : Polynomial ℤ).coeff index)| ≤
      ∑ selected : Finset E,
        |(((X - C (1 : ℤ)) ^
          (graph.graphicRank Finset.univ + selected.card -
            2 * graph.graphicRank selected) : Polynomial ℤ).coeff index)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _selected : Finset E, (2 ^ (2 * M) : ℤ) := by
      apply Finset.sum_le_sum
      intro selected _
      exact hterm selected
    _ = (2 ^ M : ℤ) * (2 ^ (2 * M) : ℤ) := by
      simp [M, Fintype.card_finset]
    _ = (2 ^ (3 * M) : ℤ) := by
      rw [← pow_add]
      congr 1
      omega

private theorem intBitEncoding_size_le_of_natAbs_le_pow
    (M : ℕ) (value : ℤ)
    (hvalue : value.natAbs ≤ 2 ^ (3 * M)) :
    intBitEncoding.size value ≤ 3 * M + 2 := by
  have hpow : value.natAbs < 2 ^ (3 * M + 1) := by
    rw [pow_succ]
    have hpositive : 0 < 2 ^ (3 * M) := pow_pos (by norm_num) _
    omega
  have hsize := Nat.size_le.mpr hpow
  cases value with
  | ofNat number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      simp only [intBitEncoding_size_ofNat, hlen]
      simpa using hsize
  | negSucc number =>
      have hlen : (Computability.encodeNat number).length =
          number.size := by
        simpa only [encodeNat_length] using
          encodeNat_length_eq_natSize number
      have hmono : number.size ≤ (number + 1).size :=
        Nat.size_le_size (by omega)
      simp only [intBitEncoding_size_negSucc, hlen]
      simpa using hmono.trans hsize

/-- The complete framed curve-oracle answer word is quadratic in the
number of named edge occurrences. This includes signed integer bits
and all self-delimiting list tokens. -/
theorem edgeOccurrenceDiagonalRankPolynomial_word_length_le
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) :
    (encodeDiagonalCurve
      (edgeOccurrenceDiagonalRankPolynomial graph)).length ≤
        2 + 2 * (2 * Fintype.card E + 1) *
          (3 * Fintype.card E + 3) := by
  let p := edgeOccurrenceDiagonalRankPolynomial graph
  let M := Fintype.card E
  let entries := diagonalCurveCoefficients p
  have hlength : entries.length ≤ 2 * M + 1 := by
    simp only [entries, diagonalCurveCoefficients_length]
    have hdegree :=
      edgeOccurrenceDiagonalRankPolynomial_natDegree_le graph
    change p.natDegree ≤ 2 * M at hdegree
    omega
  have hentry : ∀ value ∈ entries,
      intBitEncoding.size value ≤ 3 * M + 2 := by
    intro value hvalue
    obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hvalue
    have habs := edgeOccurrenceDiagonalRankPolynomial_coeff_abs_le
      graph index.val
    have hnat : (p.coeff index.val).natAbs ≤ 2 ^ (3 * M) := by
      change |p.coeff index.val| ≤ (2 ^ (3 * M) : ℤ) at habs
      rw [← Int.natCast_natAbs] at habs
      exact_mod_cast habs
    exact intBitEncoding_size_le_of_natAbs_le_pow M _ hnat
  have htokens := listEncodingTokenCount_le intBitEncoding
    entries (3 * M + 2) hentry
  rw [encodeDiagonalCurve, encodeBits_length]
  change (listBitEncoding intBitEncoding).size entries ≤
    2 + 2 * (2 * M + 1) * (3 * M + 3)
  rw [listBitEncoding_size]
  nlinarith [Nat.mul_le_mul_right (3 * M + 3) hlength]

/-- The same response bound for the actual paired-dart public curve
oracle, expressed using its canonical sorted edge occurrences. -/
theorem planarPottsDiagonalRankPolynomial_word_length_le
    (input : PlanarPottsInput) :
    (encodeDiagonalCurve
      (planarPottsDiagonalRankPolynomial input)).length ≤
        2 + 2 *
          (2 * (planarPottsSortedEdgeRepresentatives input.val).length + 1) *
            (3 * (planarPottsSortedEdgeRepresentatives input.val).length + 3) := by
  rw [planarPottsDiagonalRankPolynomial_eq_sortedGraph]
  simpa using edgeOccurrenceDiagonalRankPolynomial_word_length_le
    (planarPottsSortedOccurrenceGraph input)

end Undec.Core.Holant.Problem
