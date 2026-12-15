module

public import Undec.Core.Holant.Problem.CountingCircuitEncoding

/-!
# Local numeric Tseitin writer semantics

The clause row for one circuit gate is an operation on three ordinary
natural numbers.  This separates the finite table operation needed by
the eventual TM2 writer from the dependent gate syntax.  The theorem
below checks the table against the previously proved typed CNF.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Total raw conversion of one gate row to its Tseitin clauses.  An
unrecognized row has no clauses; the correctness theorem applies only
to rows printed by a typed circuit. -/
def rawGateClauses (inputs index : ℕ) :
    List ℕ → List (List (ℕ × Bool))
  | [0, 0, 0] => [[(inputs + index, false)]]
  | [1, 0, 0] => [[(inputs + index, true)]]
  | [2, external, 0] =>
      [[(inputs + index, false), (external, true)],
       [(inputs + index, true), (external, false)]]
  | [3, prior, 0] =>
      [[(inputs + index, false), (inputs + prior, false)],
       [(inputs + index, true), (inputs + prior, true)]]
  | [4, first, second] =>
      [[(inputs + index, false), (inputs + first, true)],
       [(inputs + index, false), (inputs + second, true)],
       [(inputs + index, true), (inputs + first, false),
        (inputs + second, false)]]
  | _ => []

/-- Remove the finite-bound proof from a numbered circuit literal. -/
def CircuitLiteral.rawNumber {inputs gates : ℕ}
    (literal : CircuitLiteral inputs gates) : ℕ × Bool :=
  (literal.number, literal.positive)

/-- The total numeric compiler folds the local gate-clause operation
over the supplied row list and appends a positive output unit clause. -/
def rawCircuitCNF (inputs output : ℕ)
    (rows : List (List ℕ)) : List (List (ℕ × Bool)) :=
  (rows.mapIdx (fun index row =>
    rawGateClauses inputs index row)).flatten ++
    [[(inputs + output, true)]]

/-- The complete numeric CNF word printed from a raw circuit table.
The variable count is unary, matching the source `ThreeCNF` encoding. -/
def rawCircuitCNFWord (inputs gates output : ℕ)
    (rows : List (List ℕ)) : List Statement.Alphabet :=
  Statement.encodePair ThreeCNF.encodeUnaryCount
    (Statement.encodeList
      (Statement.encodeList
        (Statement.encodePair Statement.encodeNat Statement.encodeBool)))
    (inputs + gates, rawCircuitCNF inputs output rows)

private theorem encodeList_map_congr
    {A B : Type} (first : B → List Statement.Alphabet)
    (second : A → List Statement.Alphabet) (convert : A → B)
    (xs : List A) (h : ∀ value, first (convert value) = second value) :
    Statement.encodeList first (xs.map convert) =
      Statement.encodeList second xs := by
  simp [Statement.encodeList, List.flatMap_map, h]

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- Every typed gate's numeric row prints exactly its earlier
Tseitin clauses, including the polarity of each occurrence. -/
theorem rawGateClauses_eq_gateClauses
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) :
    rawGateClauses inputs index.val (circuit.gate index).rawWord =
      (circuit.gateClauses index).map
        (List.map CircuitLiteral.rawNumber) := by
  cases hgate : circuit.gate index with
  | falseGate =>
      simp [rawGateClauses, SequentialBooleanGate.rawWord,
        gateClauses, hgate, CircuitLiteral.rawNumber,
        CircuitLiteral.number, negative]
  | trueGate =>
      simp [rawGateClauses, SequentialBooleanGate.rawWord,
        gateClauses, hgate, CircuitLiteral.rawNumber,
        CircuitLiteral.number, positive]
  | input external =>
      simp [rawGateClauses, SequentialBooleanGate.rawWord,
        gateClauses, hgate, CircuitLiteral.rawNumber,
        CircuitLiteral.number, positive, negative]

  | neg prior =>
      simp [rawGateClauses, SequentialBooleanGate.rawWord,
        gateClauses, hgate, CircuitLiteral.rawNumber,
        CircuitLiteral.number, positive, negative]
  | conj first second =>
      simp [rawGateClauses, SequentialBooleanGate.rawWord,
        gateClauses, hgate, CircuitLiteral.rawNumber,
        CircuitLiteral.number, positive, negative]

/-- The numeric list compiler agrees with the full typed circuit CNF,
including its accepting-output clause. -/
theorem rawCircuitCNF_eq_cnf
    (circuit : SequentialBooleanCircuit inputs gates) :
    rawCircuitCNF inputs circuit.output.val circuit.rawGateRows =
      circuit.cnf.map (List.map CircuitLiteral.rawNumber) := by
  simp [rawCircuitCNF, rawGateRows, cnf,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    rawGateClauses_eq_gateClauses,
    CircuitLiteral.rawNumber, CircuitLiteral.number,
    positive, Function.comp_def]

/-- The numeric clause table is precisely the finite-bound-erased
clause table in the public `ThreeCNF` instance. -/
theorem rawCircuitCNF_eq_toThreeCNF_numbers
    (circuit : SequentialBooleanCircuit inputs gates) :
    rawCircuitCNF inputs circuit.output.val circuit.rawGateRows =
      circuit.toThreeCNF.clauses.map
        (List.map (fun literal => (literal.1.val, literal.2))) := by
  rw [circuit.rawCircuitCNF_eq_cnf]
  simp [toThreeCNF, CircuitLiteral.rawNumber,
    CircuitLiteral.number, numberedLiteral,
    List.map_map, Function.comp_def]

/-- The total raw-table word compiler prints exactly the public word
of the parsimonious numbered CNF.  The standard TM2 realization of
this total function is a separate obligation. -/
theorem rawCircuitCNFWord_eq_toThreeCNF_encode
    (circuit : SequentialBooleanCircuit inputs gates) :
    rawCircuitCNFWord inputs gates circuit.output.val
        circuit.rawGateRows = circuit.toThreeCNF.encode := by
  rw [rawCircuitCNFWord, circuit.rawCircuitCNF_eq_toThreeCNF_numbers]
  have hclause (clause : List (Fin (inputs + gates) × Bool)) :
      Statement.encodeList
          (Statement.encodePair Statement.encodeNat Statement.encodeBool)
          (clause.map (fun literal => (literal.1.val, literal.2))) =
        Statement.encodeList ThreeCNF.encodeLiteral clause := by
    apply encodeList_map_congr
    intro literal
    rfl
  have htable :
      Statement.encodeList
          (Statement.encodeList
            (Statement.encodePair Statement.encodeNat Statement.encodeBool))
          (circuit.toThreeCNF.clauses.map
            (List.map (fun literal => (literal.1.val, literal.2)))) =
        Statement.encodeList
          (Statement.encodeList ThreeCNF.encodeLiteral)
          circuit.toThreeCNF.clauses := by
    apply encodeList_map_congr
    intro clause
    exact hclause clause
  change Statement.encodePair ThreeCNF.encodeUnaryCount
      (Statement.encodeList
        (Statement.encodeList
          (Statement.encodePair Statement.encodeNat Statement.encodeBool)))
      (inputs + gates, circuit.toThreeCNF.clauses.map
        (List.map (fun literal => (literal.1.val, literal.2)))) =
    Statement.encodePair ThreeCNF.encodeUnaryCount
      (Statement.encodeList (Statement.encodeList ThreeCNF.encodeLiteral))
      (inputs + gates, circuit.toThreeCNF.clauses)
  simpa [Statement.encodePair] using congrArg
    (fun word => [Computability.Γ'.bra] ++
      ThreeCNF.encodeUnaryCount (inputs + gates) ++
      [Computability.Γ'.comma] ++ word ++ [Computability.Γ'.ket]) htable

/-- The physical raw-table output has a polynomial size bound in the
complete encoded circuit input.  Its TM2 runtime is not asserted here. -/
theorem rawCircuitCNFWord_length_le_circuitWord
    (circuit : SequentialBooleanCircuit inputs gates) :
    (rawCircuitCNFWord inputs gates circuit.output.val
      circuit.rawGateRows).length ≤
        circuit.encode.length + 6 +
          (3 * circuit.encode.length + 1) *
            (3 + 3 * (circuit.encode.length + 6)) := by
  rw [circuit.rawCircuitCNFWord_eq_toThreeCNF_encode]
  exact circuit.toThreeCNF_encode_length_le_circuitWord

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
