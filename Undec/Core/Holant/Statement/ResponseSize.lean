module

public import Undec.Core.Holant.Statement.CoordinateHeight

/-!
# Oracle-response length from query length

For a fixed finite-dimensional presentation, every exact Holant answer has
linear encoded size in its query. Thus the response transcript of a truth-
table reduction has polynomial size whenever its query transcript does.
This supplies the length certificate required by `TruthTableReduction`
without an independent output-height assumption on each gadget.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Constant term of the fixed-presentation answer-length bound. -/
noncomputable def Presentation.answerLengthConstant {d : ℕ}
    (P : Presentation d) : ℕ :=
  2 + P.dimension * (11 + 2 * Nat.size P.heightBase)

/-- Coefficient of the encoded input length in the answer-length bound. -/
noncomputable def Presentation.answerLengthSlope {d : ℕ}
    (P : Presentation d) : ℕ :=
  2 * P.dimension * (Nat.size d + Nat.size P.heightBase)

theorem Presentation.answerLength_le_affine {d : ℕ}
    (P : Presentation d) (query : PlaneInput P) :
    (encodeValue P (holant P.palette query.val)).length ≤
      P.answerLengthConstant +
        P.answerLengthSlope * (encodePlaneInput P query).length := by
  have h := P.encodeValue_holant_length_le_planeInput query
  calc
    (encodeValue P (holant P.palette query.val)).length ≤
        2 + P.dimension *
          (5 + 2 * ((encodePlaneInput P query).length *
            (Nat.size d + Nat.size P.heightBase) +
            Nat.size P.heightBase + 3)) := h
    _ = P.answerLengthConstant +
          P.answerLengthSlope * (encodePlaneInput P query).length := by
      unfold Presentation.answerLengthConstant
        Presentation.answerLengthSlope
      ring

/-- A single constant absorbs both the per-query framing and the slope. -/
noncomputable def Presentation.responseFactor {d : ℕ}
    (P : Presentation d) : ℕ :=
  P.answerLengthConstant + P.answerLengthSlope + 1

/-- The encoded list of exact oracle answers is at most a fixed multiple
of the encoded list of corresponding planar queries. -/
theorem Presentation.responseList_length_le {d : ℕ}
    (P : Presentation d) (queries : List (PlaneInput P)) :
    (encodeList (encodeValue P)
      (queries.map (fun query => holant P.palette query.val))).length ≤
      P.responseFactor *
        (encodeList (encodePlaneInput P) queries).length := by
  induction queries with
  | nil =>
      simp [encodeList_length, Presentation.responseFactor]
  | cons query queries ih =>
      simp only [List.map_cons]
      rw [encodeList_length_cons, encodeList_length_cons]
      let C := P.responseFactor
      let A := P.answerLengthConstant
      let B := P.answerLengthSlope
      let q := (encodePlaneInput P query).length
      let a := (encodeValue P (holant P.palette query.val)).length
      let tailAnswers :=
        (encodeList (encodeValue P)
          (queries.map (fun query => holant P.palette query.val))).length
      let tailQueries := (encodeList (encodePlaneInput P) queries).length
      have ha : a ≤ A + B * q := P.answerLength_le_affine query
      have hB : B ≤ C := by
        change B ≤ A + B + 1
        omega
      have hA : 1 + A ≤ C := by
        change 1 + A ≤ A + B + 1
        omega
      have hmul := Nat.mul_le_mul_right q hB
      have hquery : 1 + a ≤ C * (1 + q) := by
        calc
          1 + a ≤ 1 + A + B * q := by omega
          _ ≤ C + C * q := by omega
          _ = C * (1 + q) := by ring
      have htail : tailAnswers ≤ C * tailQueries := ih
      calc
        1 + a + tailAnswers ≤
            C * (1 + q) + C * tailQueries :=
          Nat.add_le_add hquery htail
        _ = C * (1 + q + tailQueries) := by ring

/-- The response-length witness in a truth-table reduction follows from
its query-length witness for any fixed presentation. -/
theorem Presentation.responseLengthBound_of_queryLengthBound {d : ℕ}
    (P : Presentation d)
    (queries : List Bool → List (PlaneInput P))
    (hqueries : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodePlaneInput P) (queries input)).length ≤
        bound.eval (encodeBits input).length) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodeValue P)
        ((queries input).map
          (fun query => holant P.palette query.val))).length ≤
        bound.eval (encodeBits input).length := by
  obtain ⟨queryBound, hqueryBound⟩ := hqueries
  refine ⟨Polynomial.C P.responseFactor * queryBound, ?_⟩
  intro input
  calc
    (encodeList (encodeValue P)
        ((queries input).map
          (fun query => holant P.palette query.val))).length ≤
        P.responseFactor *
          (encodeList (encodePlaneInput P) (queries input)).length :=
      P.responseList_length_le (queries input)
    _ ≤ P.responseFactor *
          queryBound.eval (encodeBits input).length :=
      Nat.mul_le_mul_left _ (hqueryBound input)
    _ = (Polynomial.C P.responseFactor * queryBound).eval
          (encodeBits input).length := by simp

end Undec.Core.Holant.Statement
