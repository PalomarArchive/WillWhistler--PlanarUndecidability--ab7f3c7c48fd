module

public import Undec.Core.Holant.Problem.CountingExactThreeCNF

/-!
# Numeric row operation for exact-three CNF normalization

This file removes dependent `Fin` indices from the exact-three clause
operation. The total numeric operation pads short rows, and the raw
word printer uses the established public `ThreeCNF` encoding. On a
well-typed formula, the printed word is exactly the semantic
`exactify` output. The separate TM2 realization and running-time
certificate remain to be constructed.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

namespace ThreeCNF

/-- Total fixed-width operation on a clause of raw numeric literals. -/
def padRawClause : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | [a] => [a, a, a]
  | [a, b] => [a, b, b]
  | a :: b :: c :: _ => [a, b, c]

/-- The raw row operation never emits more than three literal
occurrences, including on malformed long input rows. -/
theorem padRawClause_length_le_three
    (clause : List (ℕ × Bool)) :
    (padRawClause clause).length ≤ 3 := by
  rcases clause with _ | ⟨a, rest⟩
  · simp [padRawClause]
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

/-- A padded raw row occupies at most three times its source row's
public encoded length. The bound includes the framed-list markers
and numeric literal payloads. -/
theorem encode_padRawClause_length_le_three_mul
    (clause : List (ℕ × Bool)) :
    (encodeList (encodePair encodeNat encodeBool)
      (padRawClause clause)).length ≤
        3 * (encodeList (encodePair encodeNat encodeBool)
          clause).length := by
  rcases clause with _ | ⟨a, rest⟩
  · simp [padRawClause, encodeList_length]
  rcases rest with _ | ⟨b, rest⟩
  · simp [padRawClause, encodeList_length]
    omega
  rcases rest with _ | ⟨c, rest⟩
  · simp [padRawClause, encodeList_length]
    omega
  simp [padRawClause, encodeList_length]
  omega

/-- The list-framed clause table pays linearly for padding every
numeric row. -/
theorem encode_padRawClauseTable_length_le_three_mul
    (clauses : List (List (ℕ × Bool))) :
    (encodeList (encodeList (encodePair encodeNat encodeBool))
      (clauses.map padRawClause)).length ≤
        3 * (encodeList
          (encodeList (encodePair encodeNat encodeBool))
          clauses).length := by
  induction clauses with
  | nil => simp [encodeList_length]
  | cons clause clauses ih =>
      simp only [List.map_cons, encodeList_length_cons]
      have hrow := encode_padRawClause_length_le_three_mul clause
      omega

/-- Erase the finite-bound proof from a numbered literal. -/
def rawLiteral {n : ℕ} (literal : Fin n × Bool) : ℕ × Bool :=
  (literal.1.val, literal.2)

theorem padRawClause_map_rawLiteral
    {n : ℕ} (clause : List (Fin n × Bool)) :
    padRawClause (clause.map rawLiteral) =
      (padClause clause).map rawLiteral := by
  rcases clause with _ | ⟨a, rest⟩
  · rfl
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

/-- Raw clause tables are handled by the same empty-clause branch as
the typed normalization. The fixed contradiction is already encoded
as a public word. -/
def rawExactCNFWord (varCount : ℕ)
    (clauses : List (List (ℕ × Bool))) : List Alphabet :=
  if [] ∈ clauses then
    exactContradiction.encode
  else
    encodePair encodeUnaryCount
      (encodeList
        (encodeList (encodePair encodeNat encodeBool)))
      (varCount, clauses.map padRawClause)

/-- The ordinary raw numeric formula word before exact-width
normalization. -/
def rawCNFWord (varCount : ℕ)
    (clauses : List (List (ℕ × Bool))) : List Alphabet :=
  encodePair encodeUnaryCount
    (encodeList
      (encodeList (encodePair encodeNat encodeBool)))
    (varCount, clauses)

/-- The total exact-width raw printer has a linear output bound in
the complete raw source word. This is the output-size resource for a
future TM2 implementation, not a running-time proof. -/
theorem rawExactCNFWord_length_le_rawCNFWord
    (varCount : ℕ) (clauses : List (List (ℕ × Bool))) :
    (rawExactCNFWord varCount clauses).length ≤
      100 + 3 * (rawCNFWord varCount clauses).length := by
  by_cases h : [] ∈ clauses
  · simp only [rawExactCNFWord, ite_eq_left h]
    have hfixed : exactContradiction.encode.length ≤ 100 := by decide
    omega
  · simp only [rawExactCNFWord, ite_eq_right h, rawCNFWord]
    rw [encodePair_length, encodePair_length]
    change 3 + (encodeUnaryCount varCount).length +
        (encodeList (encodeList (encodePair encodeNat encodeBool))
          (clauses.map padRawClause)).length ≤
      100 + 3 *
        (3 + (encodeUnaryCount varCount).length +
          (encodeList (encodeList (encodePair encodeNat encodeBool))
            clauses).length)
    have htable := encode_padRawClauseTable_length_le_three_mul clauses
    omega

private theorem encodeRawClause_eq_encodeClause
    {n : ℕ} (clause : List (Fin n × Bool)) :
    encodeList (encodePair encodeNat encodeBool)
        (clause.map rawLiteral) =
      encodeList encodeLiteral clause := by
  simp [encodeList, rawLiteral, encodeLiteral, List.flatMap_map]

private theorem encodeList_map_congr
    {A B : Type} (first : B → List Alphabet)
    (second : A → List Alphabet) (convert : A → B)
    (xs : List A) (h : ∀ value, first (convert value) = second value) :
    encodeList first (xs.map convert) = encodeList second xs := by
  simp [encodeList, List.flatMap_map, h]

private theorem encodeRawClauseTable_eq_encodeClauseTable
    {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    encodeList
        (encodeList (encodePair encodeNat encodeBool))
        (clauses.map (List.map rawLiteral)) =
      encodeList (encodeList encodeLiteral) clauses := by
  apply encodeList_map_congr
  intro clause
  exact encodeRawClause_eq_encodeClause clause

/-- Erasing `Fin` proofs from typed clauses prints their exact
ordinary public formula word. -/
theorem rawCNFWord_eq_encode
    (formula : ThreeCNF) :
    rawCNFWord formula.varCount
        (formula.clauses.map (List.map rawLiteral)) =
      formula.encode := by
  have htable := encodeRawClauseTable_eq_encodeClauseTable
    formula.clauses
  simpa [rawCNFWord, ThreeCNF.encode, encodePair] using congrArg
    (fun word => [Computability.Γ'.bra] ++
      encodeUnaryCount formula.varCount ++
      [Computability.Γ'.comma] ++ word ++
      [Computability.Γ'.ket]) htable

theorem empty_mem_rawClauseTable_iff
    {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    [] ∈ clauses.map (List.map rawLiteral) ↔
      [] ∈ clauses := by
  simp

/-- The total numeric row operation prints exactly the typed
parsimonious normalized formula word. -/
theorem rawExactCNFWord_eq_exactify_encode
    (formula : ThreeCNF) :
    rawExactCNFWord formula.varCount
        (formula.clauses.map (List.map rawLiteral)) =
      formula.exactify.encode := by
  by_cases h : [] ∈ formula.clauses
  · have hr : [] ∈
        formula.clauses.map (List.map rawLiteral) :=
      (empty_mem_rawClauseTable_iff (clauses := formula.clauses)).mpr h
    simp [rawExactCNFWord, exactify, h, hr]
  · have hr : [] ∉
        formula.clauses.map (List.map rawLiteral) :=
      mt (empty_mem_rawClauseTable_iff (clauses := formula.clauses)).mp h
    have htable := encodeRawClauseTable_eq_encodeClauseTable
      (formula.clauses.map padClause)
    have hrows :
        (formula.clauses.map (List.map rawLiteral)).map
            padRawClause =
          (formula.clauses.map padClause).map
            (List.map rawLiteral) := by
      simp [List.map_map, padRawClause_map_rawLiteral,
        Function.comp_def]
    have hexact : formula.exactify = exactifyNoEmpty formula h := by
      simp [exactify, h]
    rw [hexact]
    simp only [rawExactCNFWord, ite_eq_right hr,
      ExactThreeCNF.encode, exactifyNoEmpty, ThreeCNF.encode]
    rw [hrows]
    simpa [encodePair] using congrArg
      (fun word => [Computability.Γ'.bra] ++
        encodeUnaryCount formula.varCount ++
        [Computability.Γ'.comma] ++ word ++
        [Computability.Γ'.ket]) htable

/-- The total raw printer's output has a polynomial bound on typed
public formula words. Its TM2 running time is a separate theorem. -/
theorem rawExactCNFWord_length_le_formulaWord
    (formula : ThreeCNF) :
    (rawExactCNFWord formula.varCount
      (formula.clauses.map (List.map rawLiteral))).length ≤
        100 + (formula.encode.length + 1) *
          (25 + 3 * formula.encode.length) := by
  rw [rawExactCNFWord_eq_exactify_encode]
  exact formula.exactify_encode_length_le

end ThreeCNF

/-- The total numeric circuit-to-exact-three-CNF word operation. This
composes the existing raw Tseitin table writer with the raw padding
writer. -/
def rawCircuitExactCNFWord
    (inputs gates output : ℕ) (rows : List (List ℕ)) :
    List Alphabet :=
  ThreeCNF.rawExactCNFWord (inputs + gates)
    (rawCircuitCNF inputs output rows)

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- On a typed circuit, the total numeric operation prints exactly
the public word of the parsimonious exact-three-CNF reduction. -/
theorem rawCircuitExactCNFWord_eq_toExactThreeCNF_encode
    (circuit : SequentialBooleanCircuit inputs gates) :
    rawCircuitExactCNFWord inputs gates circuit.output.val
        circuit.rawGateRows =
      circuit.toThreeCNF.exactify.encode := by
  unfold rawCircuitExactCNFWord
  rw [circuit.rawCircuitCNF_eq_toThreeCNF_numbers]
  change ThreeCNF.rawExactCNFWord
      circuit.toThreeCNF.varCount
      (circuit.toThreeCNF.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
    circuit.toThreeCNF.exactify.encode
  exact ThreeCNF.rawExactCNFWord_eq_exactify_encode
    circuit.toThreeCNF

/-- The numeric circuit writer's exact output has a polynomial
public length bound paid by the encoded circuit input. Its finite TM2
implementation is still a separate obligation. -/
theorem rawCircuitExactCNFWord_length_le_circuitWord
    (circuit : SequentialBooleanCircuit inputs gates) :
    (rawCircuitExactCNFWord inputs gates circuit.output.val
      circuit.rawGateRows).length ≤
        let sourceBound :=
          circuit.encode.length + 6 +
            (3 * circuit.encode.length + 1) *
              (3 + 3 * (circuit.encode.length + 6))
        100 + (sourceBound + 1) * (25 + 3 * sourceBound) := by
  rw [circuit.rawCircuitExactCNFWord_eq_toExactThreeCNF_encode]
  exact circuit.toExactThreeCNF_encode_length_le_circuitWord

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
