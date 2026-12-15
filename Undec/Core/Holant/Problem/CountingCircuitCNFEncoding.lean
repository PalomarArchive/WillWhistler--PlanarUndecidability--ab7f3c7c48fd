module

public import Undec.Core.Holant.Problem.CountingCircuitCNF
public import Undec.Core.Holant.Statement.EncodingSize

/-!
# Public bit-size envelope for the parsimonious circuit CNF

The semantic Tseitin clauses have at most three literals each and a
linear number of clauses. The nested statement encodings therefore
have a polynomial word-length bound in the circuit's input and gate
counts. A standard TM2 writer and the arbitrary verifier-to-circuit
compiler remain separate tasks.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

namespace CircuitLiteral

variable {inputs gates : ℕ}

/-- Input-variable numbers precede auxiliary-gate numbers. -/
def number (literal : CircuitLiteral inputs gates) : ℕ :=
  (finSumFinEquiv literal.wire : Fin (inputs + gates)).val

theorem number_lt (literal : CircuitLiteral inputs gates) :
    literal.number < inputs + gates :=
  (finSumFinEquiv literal.wire : Fin (inputs + gates)).isLt

/-- A literal uses one numeric variable and one sign bit. -/
def encode (literal : CircuitLiteral inputs gates) : List Alphabet :=
  encodePair encodeNat encodeBool (literal.number, literal.positive)

theorem encode_length_le (literal : CircuitLiteral inputs gates) :
    literal.encode.length ≤ inputs + gates + 5 := by
  simp only [encode, encodePair_length, encodeBool_length]
  have hnumber := literal.number_lt
  have hnat := encodeNat_length_le_self_add_one literal.number
  omega

end CircuitLiteral

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- Framed literal and clause lists for an explicit circuit CNF. -/
def encodeCNF (circuit : SequentialBooleanCircuit inputs gates) :
    List Alphabet :=
  encodeList (encodeList CircuitLiteral.encode) circuit.cnf

private theorem encodeClause_length_le
    (clause : List (CircuitLiteral inputs gates)) :
    (encodeList CircuitLiteral.encode clause).length ≤
      2 + clause.length * (inputs + gates + 6) := by
  rw [encodeList_length]
  have hentry : ∀ n ∈ clause.map (fun literal =>
      1 + literal.encode.length), n ≤ inputs + gates + 6 := by
    intro n hn
    obtain ⟨literal, _, rfl⟩ := List.mem_map.mp hn
    have h := literal.encode_length_le
    omega
  have hsum := List.sum_le_length_nsmul
    (clause.map fun literal => 1 + literal.encode.length)
    (inputs + gates + 6) hentry
  simp only [List.length_map, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

/-- The concrete nested public word is polynomial in the circuit's
two size parameters, before any TM2 runtime theorem is invoked. -/
theorem encodeCNF_length_le
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.encodeCNF.length ≤
      2 + (3 * gates + 1) *
        (3 + 3 * (inputs + gates + 6)) := by
  unfold encodeCNF
  rw [encodeList_length]
  have hentry : ∀ n ∈ circuit.cnf.map (fun clause =>
      1 + (encodeList CircuitLiteral.encode clause).length),
      n ≤ 3 + 3 * (inputs + gates + 6) := by
    intro n hn
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hn
    have hwidth := circuit.cnf_clause_width_le clause hclause
    have hclen := encodeClause_length_le clause
    nlinarith
  have hsum := List.sum_le_length_nsmul
    (circuit.cnf.map fun clause =>
      1 + (encodeList CircuitLiteral.encode clause).length)
    (3 + 3 * (inputs + gates + 6)) hentry
  have hsum' :
      (circuit.cnf.map fun clause =>
        1 + (encodeList CircuitLiteral.encode clause).length).sum ≤
        circuit.cnf.length *
          (3 + 3 * (inputs + gates + 6)) := by
    simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using hsum
  have hcount := circuit.cnf_length_le
  have hmono := Nat.mul_le_mul_right
    (3 + 3 * (inputs + gates + 6)) hcount
  omega

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
