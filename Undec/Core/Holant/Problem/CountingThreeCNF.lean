module

public import Undec.Core.Holant.Problem.CountingCircuitCNFEncoding
public import Undec.Core.Holant.Statement.EncodingProperties
public import Undec.Core.Holant.Encoding.Basic

/-!
# A numbered width-three CNF counting source

This removes the circuit-specific sum of input and gate variables from
the target formula.  Each formula has a finite, numbered Boolean
variable set, explicit clauses, and a proof of the width bound.  The
Tseitin circuit construction supplies such a formula with exactly the
same accepting count.  Its public word carries the variable count and
all signed literal occurrences; the width proof is erased.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

/-- A formula with numbered Boolean variables and clauses of width at
most three.  Empty clauses are permitted and have no satisfying word. -/
structure ThreeCNF where
  varCount : ℕ
  clauses : List (List (Fin varCount × Bool))
  width : ∀ clause ∈ clauses, clause.length ≤ 3

namespace ThreeCNF

/-- Exact satisfaction of a numbered clause list. -/
def Satisfies (formula : ThreeCNF)
    (bits : Fin formula.varCount → Bool) : Prop :=
  ∀ clause ∈ formula.clauses,
    ∃ literal ∈ clause, bits literal.1 = literal.2

instance (formula : ThreeCNF) (bits : Fin formula.varCount → Bool) :
    Decidable (formula.Satisfies bits) := by
  unfold Satisfies
  infer_instance

/-- The exact count over one fixed-length Boolean witness word. -/
def count (formula : ThreeCNF) : ℕ :=
  ∑ bits : Fin formula.varCount → Bool,
    if formula.Satisfies bits then 1 else 0

/-- A formula has at most one counted model per Boolean witness word. -/
theorem count_le_two_pow (formula : ThreeCNF) :
    formula.count ≤ 2 ^ formula.varCount := by
  classical
  unfold count
  calc
    (∑ bits : Fin formula.varCount → Bool,
      if formula.Satisfies bits then 1 else 0) ≤
        ∑ _bits : Fin formula.varCount → Bool, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro bits _
          split_ifs <;> omega
    _ = 2 ^ formula.varCount := by simp

/-- A signed numbered literal in the public finite alphabet. -/
def encodeLiteral {varCount : ℕ}
    (literal : Fin varCount × Bool) : List Alphabet :=
  encodePair encodeNat encodeBool (literal.1.val, literal.2)

/-- A unary count marker makes every potential witness bit visible in
the input word length, including variables absent from all clauses. -/
def encodeUnaryCount (count : ℕ) : List Alphabet :=
  List.replicate count (Computability.Γ'.bit false)

private theorem encodeUnaryCount_injective :
    Function.Injective encodeUnaryCount := by
  intro first second h
  have hlength := congrArg List.length h
  simpa [encodeUnaryCount] using hlength

/-- Unary variable count and the complete framed clause table. -/
def encode (formula : ThreeCNF) : List Alphabet :=
  encodePair encodeUnaryCount (encodeList (encodeList encodeLiteral))
    (formula.varCount, formula.clauses)

/-- The public word pays at least one symbol for each Boolean witness
bit, even if the corresponding variable never occurs in a clause. -/
theorem varCount_le_encode_length (formula : ThreeCNF) :
    formula.varCount ≤ formula.encode.length := by
  simp [encode, encodePair_length, encodeUnaryCount]
  omega

/-- The exact count has an output word linear in the public formula
word.  Unary width pays for variables absent from the clause table. -/
theorem encodeNat_count_length_le_encode_length_add_one
    (formula : ThreeCNF) :
    (encodeNat formula.count).length ≤ formula.encode.length + 1 := by
  have hlt : formula.count < 2 ^ (formula.varCount + 1) := by
    calc
      formula.count ≤ 2 ^ formula.varCount := formula.count_le_two_pow
      _ < 2 ^ (formula.varCount + 1) := by
        rw [pow_succ]
        have hpositive := pow_pos (by omega : 0 < (2 : ℕ))
          formula.varCount
        omega
  have hsize := Nat.size_le.mpr hlt
  have hnat : (encodeNat formula.count).length = formula.count.size := by
    simpa [encodeNat_length] using
      (Undec.Core.Holant.natBitEncoding_size_eq_natSize formula.count)
  have hwidth := formula.varCount_le_encode_length
  omega

private theorem encodeLiteral_injective {varCount : ℕ} :
    Function.Injective (encodeLiteral (varCount := varCount)) := by
  intro first second h
  have hpair : (first.1.val, first.2) = (second.1.val, second.2) :=
    encodePair_injective_of_noComma encodeNat encodeBool
      encodeNat_injective encodeBool_injective
      (by intro n; simp [encodeNat]) h
  exact Prod.ext (Fin.ext (congrArg Prod.fst hpair))
    (congrArg (fun pair : ℕ × Bool => pair.2) hpair)

private def literalPayload {varCount : ℕ}
    (literal : Fin varCount × Bool) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat literal.1.val ++
    [Computability.Γ'.comma] ++ encodeBool literal.2

private theorem encodeLiteral_eq_payload {varCount : ℕ}
    (literal : Fin varCount × Bool) :
    encodeLiteral literal = literalPayload literal ++
      [Computability.Γ'.ket] := by
  simp [encodeLiteral, literalPayload, encodePair, List.append_assoc]

private theorem ket_not_mem_literalPayload {varCount : ℕ}
    (literal : Fin varCount × Bool) :
    Computability.Γ'.ket ∉ literalPayload literal := by
  simp [literalPayload, encodeNat, encodeBool]

private theorem encodeClause_prefix_cancel {varCount : ℕ}
    (first second : List (Fin varCount × Bool))
    (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeLiteral first ++ tail₁ =
      encodeList encodeLiteral second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ :=
  encodeList_prefix_cancel_of_terminal
    (encodeLiteral (varCount := varCount)) literalPayload []
    encodeLiteral_injective encodeLiteral_eq_payload
    ket_not_mem_literalPayload first second tail₁ tail₂ h

private theorem encodeClauseTable_injective {varCount : ℕ} :
    Function.Injective
      (encodeList (encodeList (encodeLiteral (varCount := varCount)))) := by
  intro first second h
  exact (encodeList_prefix_cancel_of_element
    (encodeList (encodeLiteral (varCount := varCount)))
    encodeClause_prefix_cancel first second [] []
    (by simpa using h)).1

/-- The public word determines the variable width and every numbered,
signed clause.  The proof of the width bound carries no bits. -/
theorem encode_injective : Function.Injective encode := by
  rintro ⟨firstCount, firstClauses, firstWidth⟩
    ⟨secondCount, secondClauses, secondWidth⟩ h
  have hshape :
      Computability.Γ'.bra ::
        (encodeUnaryCount firstCount ++
          Computability.Γ'.comma ::
            (encodeList (encodeList encodeLiteral) firstClauses ++
              [Computability.Γ'.ket])) =
      Computability.Γ'.bra ::
        (encodeUnaryCount secondCount ++
          Computability.Γ'.comma ::
            (encodeList (encodeList encodeLiteral) secondClauses ++
              [Computability.Γ'.ket])) := by
    simpa [encode, encodePair, List.append_assoc] using h
  obtain ⟨hcountCode, hclausesCode⟩ :=
    append_marker_inj Computability.Γ'.comma
      (encodeUnaryCount firstCount)
      (encodeList (encodeList encodeLiteral) firstClauses ++
        [Computability.Γ'.ket])
      (encodeUnaryCount secondCount)
      (encodeList (encodeList encodeLiteral) secondClauses ++
        [Computability.Γ'.ket])
      (by simp [encodeUnaryCount]) (by simp [encodeUnaryCount])
      (List.cons.inj hshape).2
  have hcount : firstCount = secondCount :=
    encodeUnaryCount_injective hcountCode
  cases hcount
  have hclauses : firstClauses = secondClauses :=
    encodeClauseTable_injective
      (List.append_cancel_right hclausesCode)
  cases hclauses
  rfl

end ThreeCNF

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- Relabel a circuit literal by its single numbered variable. -/
def numberedLiteral (literal : CircuitLiteral inputs gates) :
    Fin (inputs + gates) × Bool :=
  (finSumFinEquiv literal.wire, literal.positive)

/-- The explicitly numbered width-three CNF compiled from a circuit. -/
def toThreeCNF (circuit : SequentialBooleanCircuit inputs gates) :
    ThreeCNF where
  varCount := inputs + gates
  clauses := circuit.cnf.map (List.map numberedLiteral)
  width := by
    intro clause hclause
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hclause
    simpa using circuit.cnf_clause_width_le original horiginal

/-- Numbered literal truth is the original circuit-literal truth. -/
theorem numberedLiteral_holds
    (literal : CircuitLiteral inputs gates)
    (bits : Fin (inputs + gates) → Bool) :
    bits (numberedLiteral literal).1 = (numberedLiteral literal).2 ↔
      literal.holds (bits ∘ finSumFinEquiv) := by
  rfl

/-- The two CNF representations have exactly the same models. -/
theorem toThreeCNF_satisfies_iff
    (circuit : SequentialBooleanCircuit inputs gates)
    (bits : Fin (inputs + gates) → Bool) :
    (circuit.toThreeCNF).Satisfies bits ↔
      circuit.CNFFinHolds bits := by
  unfold ThreeCNF.Satisfies CNFFinHolds CNFHolds toThreeCNF
  constructor
  · intro h clause hclause
    obtain ⟨literal, hliteral, hholds⟩ :=
      h (clause.map numberedLiteral)
        (List.mem_map.mpr ⟨clause, hclause, rfl⟩)
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hliteral
    exact ⟨source, hsource,
      (numberedLiteral_holds source bits).mp hholds⟩
  · intro h numbered hnumbered
    obtain ⟨clause, hclause, rfl⟩ := List.mem_map.mp hnumbered
    obtain ⟨literal, hliteral, hholds⟩ := h clause hclause
    exact ⟨numberedLiteral literal,
      List.mem_map.mpr ⟨literal, hliteral, rfl⟩,
      (numberedLiteral_holds literal bits).mpr hholds⟩

/-- The compiled formula is parsimonious over numbered Boolean words. -/
theorem count_toThreeCNF
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.toThreeCNF.count =
      Fintype.card circuit.AcceptingInputs := by
  classical
  rw [circuit.card_acceptingInputs_eq_cnfFinSum]
  unfold ThreeCNF.count
  apply Finset.sum_congr rfl
  intro bits _
  exact if_congr (circuit.toThreeCNF_satisfies_iff bits) rfl rfl

/-- The numbered formula uses the previously bounded clause word,
framed with a unary variable count. -/
theorem toThreeCNF_encode
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.toThreeCNF.encode =
      encodePair ThreeCNF.encodeUnaryCount
        (encodeList (encodeList CircuitLiteral.encode))
        (inputs + gates, circuit.cnf) := by
  have hclause (clause : List (CircuitLiteral inputs gates)) :
      encodeList ThreeCNF.encodeLiteral (clause.map numberedLiteral) =
        encodeList CircuitLiteral.encode clause := by
    simp [encodeList, ThreeCNF.encodeLiteral, CircuitLiteral.encode,
      CircuitLiteral.number, numberedLiteral, List.flatMap_map]
  have houter :
      encodeList (encodeList ThreeCNF.encodeLiteral)
          (circuit.cnf.map (List.map numberedLiteral)) =
        encodeList (encodeList CircuitLiteral.encode) circuit.cnf := by
    change [Computability.Γ'.bra] ++
        (circuit.cnf.map (List.map numberedLiteral)).flatMap
          (fun clause => Computability.Γ'.comma ::
            encodeList ThreeCNF.encodeLiteral clause) ++
          [Computability.Γ'.ket] =
      [Computability.Γ'.bra] ++
        circuit.cnf.flatMap
          (fun clause => Computability.Γ'.comma ::
            encodeList CircuitLiteral.encode clause) ++
          [Computability.Γ'.ket]
    rw [List.flatMap_map]
    have hfun :
        (fun clause : List (CircuitLiteral inputs gates) =>
          Computability.Γ'.comma ::
            encodeList ThreeCNF.encodeLiteral
              (clause.map numberedLiteral)) =
        (fun clause => Computability.Γ'.comma ::
          encodeList CircuitLiteral.encode clause) := by
      funext clause
      rw [hclause]
    rw [hfun]
  change encodePair ThreeCNF.encodeUnaryCount
      (encodeList (encodeList ThreeCNF.encodeLiteral))
      (inputs + gates, circuit.cnf.map (List.map numberedLiteral)) =
    encodePair ThreeCNF.encodeUnaryCount
      (encodeList (encodeList CircuitLiteral.encode))
      (inputs + gates, circuit.cnf)
  simpa only [encodePair] using congrArg
    (fun word => [Computability.Γ'.bra] ++
      ThreeCNF.encodeUnaryCount (inputs + gates) ++
      [Computability.Γ'.comma] ++ word ++ [Computability.Γ'.ket]) houter

/-- The complete numbered formula word has polynomial length in its
input and gate counts. -/
theorem toThreeCNF_encode_length_le
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.toThreeCNF.encode.length ≤
      inputs + gates + 6 +
        (3 * gates + 1) *
          (3 + 3 * (inputs + gates + 6)) := by
  rw [circuit.toThreeCNF_encode, encodePair_length]
  change 3 + (ThreeCNF.encodeUnaryCount (inputs + gates)).length +
      (encodeList (encodeList CircuitLiteral.encode) circuit.cnf).length ≤
    inputs + gates + 6 +
      (3 * gates + 1) * (3 + 3 * (inputs + gates + 6))
  have hcount :
      (ThreeCNF.encodeUnaryCount (inputs + gates)).length =
        inputs + gates := by simp [ThreeCNF.encodeUnaryCount]
  have hcnf := circuit.encodeCNF_length_le
  simp only [encodeCNF] at hcnf
  omega

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
