module

public import Undec.Core.Holant.Source.CombinatorialMap
public import Undec.Core.Holant.Statement.EncodingProperties
public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Reduction.FiniteQueryComposition
public import Mathlib.Tactic

/-!
# A named planar Potts hardness anchor

At three states and edge weight `-1`, the random-cluster/Potts spin sum
counts proper three-colourings. We use connected plane map codes with no
isolated vertices. A dart colouring is constant on each vertex rotation
orbit, so it represents exactly one colour choice per vertex; each paired
edge requires different endpoint colours.

This file defines the reduction target.
`NumberedThreeColouringHuntSharpAnchor.lean` proves its completeness.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source
open Undec.Core.Holant.Reduction.Exact

/-- A certified nonempty connected plane map; its planarity proof carries
no bits in the public input encoding. -/
abbrev PlanarPottsInput := {code : MapCode // code.IsPlane}

/-- A proper three-colouring represented on darts. Rotation invariance
identifies the darts of each vertex. The edge condition is symmetric because
the pairing is involutive on certified inputs. -/
def ProperThreeColouring (code : MapCode)
    (colour : Fin code.dartCount → Fin 3) : Prop :=
  (∀ dart, colour (code.rotation dart) = colour dart) ∧
    (∀ dart, colour (code.pairing dart) ≠ colour dart)

instance (code : MapCode) (colour : Fin code.dartCount → Fin 3) :
    Decidable (ProperThreeColouring code colour) := by
  unfold ProperThreeColouring
  infer_instance

/-- The proper-three-colouring count, equivalently the three-state
zero-temperature antiferromagnetic Potts partition function on this map. -/
def planarThreeColouringCount (input : PlanarPottsInput) : ℕ :=
  ∑ colour : Fin input.val.dartCount → Fin 3,
    if ProperThreeColouring input.val colour then 1 else 0

/-- Public finite-alphabet map word: dart count followed by the rotation
and pairing tables, both in numeric dart order. The count splits the two
equally long tables. -/
def encodePlanarPottsInput (input : PlanarPottsInput) : List Alphabet :=
  encodePair encodeNat (encodeList encodeNat)
    (input.val.dartCount,
      List.ofFn (fun dart : Fin input.val.dartCount =>
        (input.val.rotation dart).val) ++
      List.ofFn (fun dart : Fin input.val.dartCount =>
        (input.val.pairing dart).val))

/-- The public Potts word determines the complete numbered rotation system.
The planarity certificate is proof-irrelevant and carries no input bits. -/
theorem encodePlanarPottsInput_injective :
    Function.Injective encodePlanarPottsInput := by
  intro first second hcode
  have hpair :
      (first.val.dartCount,
        List.ofFn (fun dart : Fin first.val.dartCount =>
          (first.val.rotation dart).val) ++
        List.ofFn (fun dart : Fin first.val.dartCount =>
          (first.val.pairing dart).val)) =
      (second.val.dartCount,
        List.ofFn (fun dart : Fin second.val.dartCount =>
          (second.val.rotation dart).val) ++
        List.ofFn (fun dart : Fin second.val.dartCount =>
          (second.val.pairing dart).val)) := by
    exact encodePair_injective_of_noComma
      encodeNat (encodeList encodeNat)
      encodeNat_injective encodeNatList_injective
      (by intro n; simp [encodeNat]) hcode
  apply Subtype.ext
  cases first with
  | mk first hfirst =>
    cases second with
    | mk second hsecond =>
      cases first with
      | mk firstCount firstRotation firstPairing =>
        cases second with
        | mk secondCount secondRotation secondPairing =>
          have hcount : firstCount = secondCount := congrArg Prod.fst hpair
          cases hcount
          have htables := congrArg Prod.snd hpair
          obtain ⟨hrotationTable, hpairingTable⟩ :=
            List.append_inj htables (by simp)
          have hrotation : firstRotation = secondRotation := by
            funext dart
            apply Fin.ext
            exact congrFun (List.ofFn_injective hrotationTable) dart
          have hpairing : firstPairing = secondPairing := by
            funext dart
            apply Fin.ext
            exact congrFun (List.ofFn_injective hpairingTable) dart
          cases hrotation
          cases hpairing
          rfl

/-- Recovery input for an ordered list of exact natural-number answers. -/
def encodePottsRecoveryInput
    (input : List Bool × List ℕ) : List Alphabet :=
  encodePair encodeBits (encodeList encodeNat) input

/-- A machine-certified finite-query reduction to the named planar
three-colouring source. The response bound follows from its query bound. -/
structure PlanarPottsFiniteQuery (source : List Bool → ℕ) extends
    FiniteQuery source planarThreeColouringCount where
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList encodePlanarPottsInput) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime
      encodePottsRecoveryInput encodeNat
      (fun xy => recover xy.1 xy.2))
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList encodePlanarPottsInput (queries input)).length ≤
      bound.eval (encodeBits input).length

theorem planarThreeColouringCount_le (input : PlanarPottsInput) :
    planarThreeColouringCount input ≤ 3 ^ input.val.dartCount := by
  classical
  unfold planarThreeColouringCount
  calc
    (∑ colour : Fin input.val.dartCount → Fin 3,
      if ProperThreeColouring input.val colour then 1 else 0) ≤
        ∑ _colour : Fin input.val.dartCount → Fin 3, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro colour _
          split_ifs <;> omega
    _ = 3 ^ input.val.dartCount := by
      simp

theorem encodeNat_planarThreeColouringCount_length_le
    (input : PlanarPottsInput) :
    (encodeNat (planarThreeColouringCount input)).length ≤
      2 * input.val.dartCount + 1 := by
  have hpow : 3 ^ input.val.dartCount ≤ 2 ^ (2 * input.val.dartCount) := by
    calc
      3 ^ input.val.dartCount ≤ 4 ^ input.val.dartCount :=
        Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * input.val.dartCount) := by
        rw [pow_mul]
        norm_num
  have hlt : planarThreeColouringCount input <
      2 ^ (2 * input.val.dartCount + 1) := by
    calc
      planarThreeColouringCount input ≤ 3 ^ input.val.dartCount :=
        planarThreeColouringCount_le input
      _ ≤ 2 ^ (2 * input.val.dartCount) := hpow
      _ < 2 ^ (2 * input.val.dartCount + 1) := by
        rw [pow_succ]
        have hpos := pow_pos (by omega : 0 < (2 : ℕ))
          (2 * input.val.dartCount)
        omega
  have hsize := Nat.size_le.mpr hlt
  have hnat :
      (encodeNat (planarThreeColouringCount input)).length =
        (planarThreeColouringCount input).size := by
    simpa [encodeNat_length] using
      (Undec.Core.Holant.natBitEncoding_size_eq_natSize
        (planarThreeColouringCount input))
  rwa [hnat]


theorem dartCount_le_encodePlanarPottsInput_length
    (input : PlanarPottsInput) :
    input.val.dartCount ≤ (encodePlanarPottsInput input).length := by
  let rotationTable := List.ofFn (fun dart : Fin input.val.dartCount =>
    (input.val.rotation dart).val)
  let pairingTable := List.ofFn (fun dart : Fin input.val.dartCount =>
    (input.val.pairing dart).val)
  have hlist := Statement.list_length_le_encodeList_length encodeNat
    (rotationTable ++ pairingTable)
  have hlen : (rotationTable ++ pairingTable).length =
      2 * input.val.dartCount := by
    simp [rotationTable, pairingTable]
    omega
  have henc : (encodePlanarPottsInput input).length =
      3 + (encodeNat input.val.dartCount).length +
        (encodeList encodeNat (rotationTable ++ pairingTable)).length := by
    simp [encodePlanarPottsInput, rotationTable, pairingTable,
      encodePair_length]
  omega


private theorem encodePlanarPottsInput_length_le_list
    (queries : List PlanarPottsInput)
    (query : PlanarPottsInput) (hquery : query ∈ queries) :
    (encodePlanarPottsInput query).length ≤
      (encodeList encodePlanarPottsInput queries).length := by
  have hmem : 1 + (encodePlanarPottsInput query).length ∈
      queries.map (fun q => 1 + (encodePlanarPottsInput q).length) :=
    List.mem_map.mpr ⟨query, hquery, rfl⟩
  have hsum := List.le_sum_of_mem hmem
  rw [encodeList_length]
  omega

/-- The complete answer list to a finite list of Potts instances has
quadratic length in the complete public query list word. -/
theorem planarThreeColouringAnswers_lengthBound
    (queries : List PlanarPottsInput) :
    (encodeList encodeNat (queries.map planarThreeColouringCount)).length ≤
      (Polynomial.C 2 + Polynomial.X *
        (Polynomial.C 2 + Polynomial.C 2 * Polynomial.X)).eval
          (encodeList encodePlanarPottsInput queries).length := by
  let M := (encodeList encodePlanarPottsInput queries).length
  have hentry : ∀ query ∈ queries,
      1 + (encodeNat (planarThreeColouringCount query)).length ≤
        2 + 2 * M := by
    intro query hquery
    have hcount := encodeNat_planarThreeColouringCount_length_le query
    have hdart := dartCount_le_encodePlanarPottsInput_length query
    have hmember := encodePlanarPottsInput_length_le_list queries query hquery
    omega
  have hsum := List.sum_le_length_nsmul
    (queries.map fun query =>
      1 + (encodeNat (planarThreeColouringCount query)).length)
    (2 + 2 * M) (by
      intro value hvalue
      obtain ⟨query, hquery, rfl⟩ := List.mem_map.mp hvalue
      exact hentry query hquery)
  have hcount : queries.length ≤ M :=
    list_length_le_encodeList_length encodePlanarPottsInput queries
  have hsum' :
      (queries.map fun query =>
        1 + (encodeNat (planarThreeColouringCount query)).length).sum ≤
          queries.length * (2 + 2 * M) := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  have hlist :
      (encodeList encodeNat (queries.map planarThreeColouringCount)).length =
        2 + (queries.map fun query =>
          1 + (encodeNat (planarThreeColouringCount query)).length).sum := by
    rw [encodeList_length, List.map_map]
    rfl
  rw [hlist]
  have hmul := Nat.mul_le_mul_right (2 + 2 * M) hcount
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-- The target's answer transcript bound is forced by its query
transcript bound. For each map with `n` darts there are at most `3^n`
colourings, so one answer needs at most `2n+1` bits; list framing adds only
a quadratic factor. -/
theorem PlanarPottsFiniteQuery.responseLengthBound
    {source : List Bool → ℕ}
    (reduction : PlanarPottsFiniteQuery source) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList encodeNat
        ((reduction.queries input).map planarThreeColouringCount)).length ≤
      bound.eval (encodeBits input).length := by
  obtain ⟨queryBound, hquery⟩ := reduction.queryLengthBound
  let answerBound : Polynomial ℕ :=
    Polynomial.C 2 + Polynomial.X *
      (Polynomial.C 2 + Polynomial.C 2 * Polynomial.X)
  refine ⟨answerBound.comp queryBound, ?_⟩
  intro input
  calc
    (encodeList encodeNat
      ((reduction.queries input).map planarThreeColouringCount)).length ≤
        answerBound.eval
          (encodeList encodePlanarPottsInput
            (reduction.queries input)).length :=
      planarThreeColouringAnswers_lengthBound (reduction.queries input)
    _ ≤ answerBound.eval
          (queryBound.eval (encodeBits input).length) :=
      (Undec.Core.Holant.Complexity.polynomial_eval_mono answerBound)
        (hquery input)
    _ = (answerBound.comp queryBound).eval
          (encodeBits input).length := by simp

/-- Every statement-level counting problem has a costed truth-table reduction
to counting proper three-colourings of connected plane maps. -/
def PlanarThreeColouringsSharpPComplete : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (PlanarPottsFiniteQuery problem.count)

end Undec.Core.Holant.Problem
