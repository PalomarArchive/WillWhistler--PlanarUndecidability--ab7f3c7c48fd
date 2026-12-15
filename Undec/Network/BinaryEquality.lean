module

public import Undec.Statement.Defs

/-! Binary-equality queries as queries to the palette with all positive-arity equalities. -/

@[expose] public section

namespace Undec

variable {K : Type} {d e : ℕ}

/-- A palette with a single listed binary equality on the structural side. -/
def binaryEqualityPalette [Zero K] [One K] (left : List (Signature K d)) : Palette K d :=
  ⟨left, [equality K d 2], false⟩

/-- A palette with the equalities of every positive arity on the structural side. -/
def allEqualitiesPalette (left : List (Signature K d)) : Palette K d :=
  ⟨left, [], true⟩

private theorem valid_binaryEquality_iff [Zero K] [One K]
    (left : List (Signature K d)) (row : Row e) :
    row.ValidStructural (binaryEqualityPalette left) ↔ row.label = 0 ∧ row.ports.length = 2 := by
  simp [Row.ValidStructural, Row.Valid, binaryEqualityPalette, equality]

theorem Code.wellFormed_allEqualities_of_binary [Zero K] [One K]
    {left : List (Signature K d)} {c : Code}
    (h : c.WellFormed (binaryEqualityPalette left)) :
    c.WellFormed (allEqualitiesPalette left) := by
  refine ⟨h.1, fun row hr => Or.inr ?_, h.2.2⟩
  obtain ⟨hlabel, harity⟩ := (valid_binaryEquality_iff left row).mp (h.2.1 row hr)
  exact ⟨rfl, hlabel, List.ne_nil_of_length_pos (by omega)⟩

/-- An implicit-equality code using only binary rows is also a code for
the corresponding listed equality. -/
theorem Code.wellFormed_binary_of_allEqualities [Zero K] [One K]
    {left : List (Signature K d)} {c : Code} (h : c.WellFormed (allEqualitiesPalette left))
    (binary : ∀ row ∈ c.right, row.ports.length = 2) : c.WellFormed (binaryEqualityPalette left) := by
  refine ⟨h.1, fun row mem => (valid_binaryEquality_iff left row).mpr ⟨?_, binary row mem⟩, h.2.2⟩
  rcases h.2.1 row mem with ⟨label, _⟩ | ⟨_, label, _⟩
  · exact (Nat.not_lt_zero _ label).elim
  · exact label

private theorem structuralValue_binaryEquality_eq_all [Zero K] [One K]
    (left : List (Signature K d)) (state : Fin e → Fin d) (row : Row e)
    (h : row.ValidStructural (binaryEqualityPalette left)) :
    structuralValue (binaryEqualityPalette left) state row =
      structuralValue (allEqualitiesPalette left) state row := by
  obtain ⟨hlabel, hports⟩ := (valid_binaryEquality_iff left row).mp h
  rcases row with ⟨label, ports⟩
  change label = 0 at hlabel
  change ports.length = 2 at hports
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hports
  subst label
  have coincident :
      (∀ x ∈ [a, b], ∀ y ∈ [a, b], state x = state y) ↔ state a = state b := by
    constructor
    · intro h
      exact h a (by simp) b (by simp)
    · intro hab x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hab]
  simp only [structuralValue, coincident]
  simp [rowValue, binaryEqualityPalette, allEqualitiesPalette, equality, Fin.forall_fin_two,
    eq_comm]

private theorem weight_binaryEquality_eq_all [CommSemiring K] {left : List (Signature K d)} {c : Code}
    (h : c.WellFormed (binaryEqualityPalette left)) (state : Fin c.edgeCount → Fin d) :
    c.weight (binaryEqualityPalette left) state = c.weight (allEqualitiesPalette left) state := by
  have rows : c.right.map (structuralValue (binaryEqualityPalette left) state) =
      c.right.map (structuralValue (allEqualitiesPalette left) state) :=
    List.map_congr_left fun row hr =>
      structuralValue_binaryEquality_eq_all left state row (h.2.1 row hr)
  change (c.left.map (rowValue left state)).prod *
      (c.right.map (structuralValue (binaryEqualityPalette left) state)).prod =
    (c.left.map (rowValue left state)).prod *
      (c.right.map (structuralValue (allEqualitiesPalette left) state)).prod
  rw [rows]

/-- Reinterpreting binary equality as an implicit equality preserves the exact sum. -/
theorem holant_binaryEquality_eq_all [CommSemiring K] {left : List (Signature K d)} {c : Code}
    (h : c.WellFormed (binaryEqualityPalette left)) :
    holant (binaryEqualityPalette left) c = holant (allEqualitiesPalette left) c :=
  Finset.sum_congr rfl fun state _ => weight_binaryEquality_eq_all h state

/-- The same reinterpretation preserves every boundary entry of an open gadget. -/
theorem gadgetValue_binaryEquality_eq_all [CommSemiring K] {left : List (Signature K d)} {c : Code}
    (h : c.WellFormed (binaryEqualityPalette left)) (x : Fin c.legs.length → Fin d) :
    gadgetValue (binaryEqualityPalette left) c x = gadgetValue (allEqualitiesPalette left) c x := by
  unfold gadgetValue
  exact Finset.sum_congr rfl fun state _ => by rw [weight_binaryEquality_eq_all h state]

/-- Keep the coefficient field and its coordinates while replacing the palette. -/
def Presentation.withPalette (P : Presentation d) (palette : Palette P.K d) : Presentation d :=
  { P with palette := palette }

def Presentation.binaryEquality (P : Presentation d) : Presentation d :=
  P.withPalette (binaryEqualityPalette P.palette.left)

def Presentation.allEqualities (P : Presentation d) : Presentation d :=
  P.withPalette (allEqualitiesPalette P.palette.left)

/-- The binary-equality input has the same rows, edge order and planar embedding in the
all-equalities palette. -/
def embedBinaryEqualityInput (P : Presentation d) (input : PlaneInput P.binaryEquality) :
    PlaneInput P.allEqualities :=
  ⟨input.val, input.property.1,
    Code.wellFormed_allEqualities_of_binary input.property.2.1, input.property.2.2⟩

@[simp] theorem encodePlaneInput_embedBinaryEquality (P : Presentation d)
    (input : PlaneInput P.binaryEquality) :
    encodePlaneInput P.allEqualities (embedBinaryEqualityInput P input) =
      encodePlaneInput P.binaryEquality input :=
  rfl

@[simp] theorem holant_embedBinaryEquality (P : Presentation d)
    (input : PlaneInput P.binaryEquality) :
    holant P.allEqualities.palette (embedBinaryEqualityInput P input).val =
      holant P.binaryEquality.palette input.val :=
  (holant_binaryEquality_eq_all input.property.2.1).symm

/-- A costed reduction to the binary-equality palette is already a costed reduction
to the all-equalities palette. The original query and recovery machines are retained. -/
def TruthTableReduction.toAllEqualities {P : Presentation d} {source : List Bool → ℕ}
    (R : TruthTableReduction P.binaryEquality source) :
    TruthTableReduction P.allEqualities source := by
  let queries (x : List Bool) := (R.queries x).map (embedBinaryEqualityInput P)
  have encoded (x : List Bool) :
      encodeList (encodePlaneInput P.allEqualities) (queries x) =
        encodeList (encodePlaneInput P.binaryEquality) (R.queries x) := by
    simp [encodeList, queries, List.flatMap_map]
  have answers (x : List Bool) :
      (queries x).map (fun q => holant P.allEqualities.palette q.val) =
        (R.queries x).map (fun q => holant P.binaryEquality.palette q.val) := by
    simp only [queries, List.map_map, Function.comp_def, holant_embedBinaryEquality]
    rfl
  refine ⟨queries, R.recover, ?_, R.recoveryPolynomialTime, ?_, ?_, ?_⟩
  · obtain ⟨machine⟩ := R.queriesPolynomialTime
    refine ⟨⟨machine.toTM2ComputableAux, machine.time, fun x => ?_⟩⟩
    rw [encoded]
    exact machine.outputsFun x
  · obtain ⟨bound, hbound⟩ := R.queryLengthBound
    exact ⟨bound, fun x => by simpa only [encoded] using hbound x⟩
  · obtain ⟨bound, hbound⟩ := R.responseLengthBound
    refine ⟨bound, fun x => ?_⟩
    rw [answers]
    exact hbound x
  · intro x
    rw [answers]
    exact R.correct x

end Undec
