module

public import Undec.Core.Holant.Problem.CountingOneInThreeNorEqv

/-!
# A numbered positive one-in-three counting problem

Every clause has three *occurrences* of numbered positive variables.
Indices may repeat, and satisfaction requires exactly one true
occurrence. The public word contains a unary variable count and all
three indices of every clause. The unary count pays for variables that
do not occur in any clause. This is the source interface for the
parsimonious planar one-in-three and three-colouring gadgets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement

structure PositiveOneInThreeCNF where
  varCount : ℕ
  clauses : List (Fin varCount × Fin varCount × Fin varCount)

namespace PositiveOneInThreeCNF

/-- The public variable at each of a clause's three occurrence slots.
Repeated variables remain repeated but the slots are distinct. -/
def rowVariable (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) : Fin 3 → Fin formula.varCount :=
  let clause := formula.clauses.get row
  ![clause.1, clause.2.1, clause.2.2]

/-- Exact Boolean semantics with repeated occurrences counted
separately. -/
def Satisfies (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) : Prop :=
  ∀ clause ∈ formula.clauses,
    OneInThree (bits clause.1) (bits clause.2.1) (bits clause.2.2)

instance (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) :
    Decidable (formula.Satisfies bits) := by
  unfold Satisfies
  infer_instance

instance (formula : PositiveOneInThreeCNF) :
    Fintype {bits : Fin formula.varCount → Bool // formula.Satisfies bits} :=
  Subtype.fintype (formula.Satisfies)

/-- Number of satisfying assignments to the complete numbered
variable set. -/
def count (formula : PositiveOneInThreeCNF) : ℕ :=
  ∑ bits : Fin formula.varCount → Bool,
    if formula.Satisfies bits then 1 else 0

theorem count_eq_card (formula : PositiveOneInThreeCNF) :
    formula.count =
      Fintype.card
        {bits : Fin formula.varCount → Bool // formula.Satisfies bits} := by
  classical
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter]

theorem count_le_two_pow (formula : PositiveOneInThreeCNF) :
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

/-- Three unsigned variable indices, in occurrence order. -/
def encodeClause {n : ℕ}
    (clause : Fin n × Fin n × Fin n) : List Alphabet :=
  encodePair encodeNat (encodePair encodeNat encodeNat)
    (clause.1.val, (clause.2.1.val, clause.2.2.val))

/-- Unary variable count followed by the complete framed clause list. -/
def encode (formula : PositiveOneInThreeCNF) : List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount (encodeList encodeClause)
    (formula.varCount, formula.clauses)

/-- Every potential witness bit is paid for by the public input word,
including variables not mentioned in a clause. -/
theorem varCount_le_encode_length (formula : PositiveOneInThreeCNF) :
    formula.varCount ≤ formula.encode.length := by
  simp [encode, encodePair_length, ThreeCNF.encodeUnaryCount]
  omega

/-- Exact answer words have length linear in the public formula word. -/
theorem encodeNat_count_length_le_encode_length_add_one
    (formula : PositiveOneInThreeCNF) :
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

end PositiveOneInThreeCNF

end Undec.Core.Holant.Problem
