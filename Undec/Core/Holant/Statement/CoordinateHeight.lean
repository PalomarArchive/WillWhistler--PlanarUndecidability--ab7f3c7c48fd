module

public import Undec.Core.Holant.Statement.RationalHeight
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinates and height in a fixed coefficient presentation

The rational coordinate map of a presentation turns multiplication by one
fixed field element into a rational matrix. The matrix entries for a finite
signature palette form a finite rational family. These facts are the first
step toward a uniform bit-size bound on exact Holant values over any fixed
number-field presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical

/-- The basis vector for one rational coordinate of a presentation. -/
noncomputable def Presentation.basisVector {d : ℕ}
    (P : Presentation d) (j : Fin P.dimension) : P.K :=
  (Module.Basis.ofEquivFun P.coordinates) j

/-- The rational matrix entry for left multiplication by one field value. -/
noncomputable def Presentation.mulCoeff {d : ℕ}
    (P : Presentation d) (a : P.K)
    (i j : Fin P.dimension) : ℚ :=
  P.coordinates (a * P.basisVector j) i

/-- Multiplication in the presented number field is a finite rational
matrix action on its coordinate vector. -/
theorem Presentation.coordinates_mul {d : ℕ}
    (P : Presentation d) (a x : P.K) (i : Fin P.dimension) :
    P.coordinates (a * x) i =
      ∑ j : Fin P.dimension,
        P.coordinates x j * P.mulCoeff a i j := by
  let b := Module.Basis.ofEquivFun P.coordinates
  have hdecomp :
      x = ∑ j : Fin P.dimension,
        P.coordinates x j • P.basisVector j := by
    simpa [b, Presentation.basisVector] using (b.sum_repr x).symm
  conv_lhs => rw [hdecomp]
  simp [Presentation.mulCoeff, Finset.mul_sum,
    Finset.sum_apply]

/-- The finite rational constants needed to multiply by a weight from
`weights`, together with the coordinates of the multiplicative identity. -/
noncomputable def Presentation.heightValues {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) : Finset ℚ := by
  classical
  exact insert 0
    ((Finset.univ.image (fun triple :
        weights × Fin P.dimension × Fin P.dimension =>
        P.mulCoeff triple.1.val triple.2.1 triple.2.2)) ∪
      (Finset.univ.image (fun i : Fin P.dimension =>
        P.coordinates 1 i)))

theorem Presentation.mulCoeff_mem_heightValues {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    {a : P.K} (ha : a ∈ weights) (i j : Fin P.dimension) :
    P.mulCoeff a i j ∈ P.heightValues weights := by
  classical
  unfold Presentation.heightValues
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  exact ⟨⟨⟨a, ha⟩, i, j⟩, Finset.mem_univ _, rfl⟩

theorem Presentation.one_coordinate_mem_heightValues {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (i : Fin P.dimension) :
    P.coordinates 1 i ∈ P.heightValues weights := by
  classical
  unfold Presentation.heightValues
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_univ _, rfl⟩

/-- All coordinates of one value use the same positive denominator and
have uniformly bounded integral numerators. -/
structure Presentation.CoordinateBound {d : ℕ}
    (P : Presentation d) (denominator numeratorBound : ℕ) (x : P.K) : Prop where
  denominator_pos : 0 < denominator
  coordinates : ∀ i : Fin P.dimension,
    ∃ numerator : ℤ,
      P.coordinates x i = Rat.divInt numerator (denominator : ℤ) ∧
      numerator.natAbs ≤ numeratorBound

/-- The identity starts with the common denominator and numerator bound
of the finite coordinate constants. -/
theorem Presentation.coordinateBound_one {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    P.CoordinateBound
      (commonDenominator (P.heightValues weights))
      (commonNumeratorBound (P.heightValues weights)) 1 := by
  refine ⟨commonDenominator_pos _, ?_⟩
  intro i
  let q := P.coordinates 1 i
  refine ⟨commonNumerator (P.heightValues weights) q, ?_, ?_⟩
  · exact (commonNumerator_eq _
      (P.one_coordinate_mem_heightValues weights i)).symm
  · exact commonNumerator_natAbs_le _
      (P.one_coordinate_mem_heightValues weights i)

/-- Multiplication by one element of a fixed finite weight family updates
the shared coordinate denominator and numerator bound by fixed factors. -/
theorem Presentation.CoordinateBound.mul_left {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    {a : P.K} (ha : a ∈ weights)
    {denominator numeratorBound : ℕ} {x : P.K}
    (hbound : P.CoordinateBound denominator numeratorBound x) :
    P.CoordinateBound
      (denominator * commonDenominator (P.heightValues weights))
      (P.dimension * numeratorBound *
        commonNumeratorBound (P.heightValues weights))
      (a * x) := by
  classical
  let values := P.heightValues weights
  let E := commonDenominator values
  let B := commonNumeratorBound values
  refine ⟨Nat.mul_pos hbound.denominator_pos
    (commonDenominator_pos values), ?_⟩
  intro i
  let left (j : Fin P.dimension) : ℤ :=
    Classical.choose (hbound.coordinates j)
  let right (j : Fin P.dimension) : ℤ :=
    commonNumerator values (P.mulCoeff a i j)
  have hleft (j : Fin P.dimension) :
      P.coordinates x j = Rat.divInt (left j) (denominator : ℤ) ∧
      (left j).natAbs ≤ numeratorBound :=
    Classical.choose_spec (hbound.coordinates j)
  have hright (j : Fin P.dimension) :
      Rat.divInt (right j) (E : ℤ) = P.mulCoeff a i j ∧
      (right j).natAbs ≤ B := by
    exact ⟨commonNumerator_eq values
      (P.mulCoeff_mem_heightValues weights ha i j),
      commonNumerator_natAbs_le values
        (P.mulCoeff_mem_heightValues weights ha i j)⟩
  have hdot := sum_mul_divInt_eq_and_bound
    (Finset.univ : Finset (Fin P.dimension))
    left right denominator E numeratorBound B
    (by intro j _; exact (hleft j).2)
    (by intro j _; exact (hright j).2)
  refine ⟨∑ j : Fin P.dimension, left j * right j, ?_, ?_⟩
  · calc
      P.coordinates (a * x) i =
          ∑ j : Fin P.dimension,
            P.coordinates x j * P.mulCoeff a i j :=
        P.coordinates_mul a x i
      _ = ∑ j : Fin P.dimension,
            Rat.divInt (left j) (denominator : ℤ) *
              Rat.divInt (right j) (E : ℤ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hleft j).1, (hright j).1]
      _ = Rat.divInt (∑ j : Fin P.dimension, left j * right j)
            ((denominator * E : ℕ) : ℤ) := hdot.1
  · simpa only [Finset.card_univ, Fintype.card_fin] using hdot.2

/-- A product of any length over the fixed weight family has one shared
denominator in every coordinate. Its numerator bound grows as a fixed-base
power of the number of factors. -/
theorem Presentation.coordinateBound_listProd {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (xs : List P.K) (hmem : ∀ x ∈ xs, x ∈ weights) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues weights)) ^ (xs.length + 1))
      (commonNumeratorBound (P.heightValues weights) *
        (P.dimension * commonNumeratorBound
          (P.heightValues weights)) ^ xs.length)
      xs.prod := by
  induction xs with
  | nil =>
      simpa using P.coordinateBound_one weights
  | cons x xs ih =>
      have hx : x ∈ weights := hmem x (by simp)
      have hxs : ∀ y ∈ xs, y ∈ weights := by
        intro y hy
        exact hmem y (by simp [hy])
      have hstep := (ih hxs).mul_left P weights hx
      simpa [List.prod_cons, pow_succ, Nat.mul_assoc,
        Nat.mul_comm, Nat.mul_left_comm] using hstep

/-- Summing values with the same coordinate denominator preserves that
denominator and scales the numerator bound by the number of summands. -/
theorem Presentation.CoordinateBound.finset_sum {d : ℕ}
    (P : Presentation d) {ι : Type} (s : Finset ι)
    (f : ι → P.K) (denominator numeratorBound : ℕ)
    (hpos : 0 < denominator)
    (hbound : ∀ a ∈ s,
      P.CoordinateBound denominator numeratorBound (f a)) :
    P.CoordinateBound denominator (s.card * numeratorBound)
      (∑ a ∈ s, f a) := by
  classical
  refine ⟨hpos, ?_⟩
  intro coord
  let numerator (a : ι) : ℤ :=
    if ha : a ∈ s then
      Classical.choose ((hbound a ha).coordinates coord)
    else 0
  have hnum (a : ι) (ha : a ∈ s) :
      P.coordinates (f a) coord =
        Rat.divInt (numerator a) (denominator : ℤ) ∧
      (numerator a).natAbs ≤ numeratorBound := by
    simp only [numerator, dite_eq_left ha]
    exact Classical.choose_spec ((hbound a ha).coordinates coord)
  refine ⟨∑ a ∈ s, numerator a, ?_, ?_⟩
  · calc
      P.coordinates (∑ a ∈ s, f a) coord =
          ∑ a ∈ s, P.coordinates (f a) coord := by
        simp only [map_sum, Finset.sum_apply]
      _ = ∑ a ∈ s,
            Rat.divInt (numerator a) (denominator : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact (hnum a ha).1
      _ = Rat.divInt (∑ a ∈ s, numerator a)
            (denominator : ℤ) := sum_divInt_eq s numerator denominator
  · calc
      (∑ a ∈ s, numerator a).natAbs ≤
          ∑ a ∈ s, (numerator a).natAbs :=
        Int.natAbs_sum_le s numerator
      _ ≤ ∑ a ∈ s, numeratorBound := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hnum a ha).2
      _ = s.card * numeratorBound := by simp

/-- The finite set of values occurring in one side's signature tables. -/
noncomputable def fieldSideValues {K : Type} {d : ℕ}
    (side : List (Signature K d)) : Finset K := by
  classical
  exact Finset.univ.image (fun ia :
    Σ i : Fin side.length, Fin (side.get i).arity → Fin d =>
    (side.get ia.1).table ia.2)

private theorem rowValue_mem_fieldSideValues
    {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d))
    (assignment : Fin e → Fin d) (row : Row e) :
    rowValue side assignment row ∈
      insert (0 : K) (fieldSideValues side) := by
  classical
  unfold rowValue
  split_ifs with hlabel
  · dsimp only
    split_ifs with harity
    · apply Finset.mem_insert_of_mem
      unfold fieldSideValues
      apply Finset.mem_image.mpr
      exact ⟨⟨⟨row.label, hlabel⟩,
        fun i => assignment
          (row.ports.get ⟨i.val, by simp [harity]⟩)⟩,
        Finset.mem_univ _, rfl⟩
    · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_self _ _

/-- Every possible row value from the fixed finite palette, including
zero for malformed rows. -/
noncomputable def Presentation.fieldPaletteValues {d : ℕ}
    (P : Presentation d) : Finset P.K := by
  classical
  exact insert 0 (fieldSideValues P.palette.left ∪
    fieldSideValues P.palette.right)

theorem Presentation.rowValue_mem_fieldPaletteValues_left {d : ℕ}
    (P : Presentation d) {e : ℕ}
    (assignment : Fin e → Fin d) (row : Row e) :
    rowValue P.palette.left assignment row ∈
      P.fieldPaletteValues := by
  classical
  have h := rowValue_mem_fieldSideValues P.palette.left assignment row
  rcases Finset.mem_insert.mp h with hzero | hside
  · exact Finset.mem_insert.mpr (Or.inl hzero)
  · exact Finset.mem_insert.mpr
      (Or.inr (Finset.mem_union_left _ hside))

theorem Presentation.rowValue_mem_fieldPaletteValues_right {d : ℕ}
    (P : Presentation d) {e : ℕ}
    (assignment : Fin e → Fin d) (row : Row e) :
    rowValue P.palette.right assignment row ∈
      P.fieldPaletteValues := by
  classical
  have h := rowValue_mem_fieldSideValues P.palette.right assignment row
  rcases Finset.mem_insert.mp h with hzero | hside
  · exact Finset.mem_insert.mpr (Or.inl hzero)
  · exact Finset.mem_insert.mpr
      (Or.inr (Finset.mem_union_right _ hside))

/-- The ordered list of all left and right row weights for one assignment. -/
def Presentation.rowWeights {d : ℕ}
    (P : Presentation d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) : List P.K :=
  (code.left.map (rowValue P.palette.left assignment)) ++
    (code.right.map (rowValue P.palette.right assignment))

theorem Presentation.rowWeights_length {d : ℕ}
    (P : Presentation d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) :
    (P.rowWeights code assignment).length =
      code.left.length + code.right.length := by
  simp [Presentation.rowWeights]

theorem Presentation.rowWeights_mem {d : ℕ}
    (P : Presentation d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d)
    {weight : P.K} (hweight : weight ∈ P.rowWeights code assignment) :
    weight ∈ P.fieldPaletteValues := by
  simp only [Presentation.rowWeights, List.mem_append,
    List.mem_map] at hweight
  rcases hweight with ⟨row, _, rfl⟩ | ⟨row, _, rfl⟩
  · exact P.rowValue_mem_fieldPaletteValues_left assignment row
  · exact P.rowValue_mem_fieldPaletteValues_right assignment row

theorem Presentation.holant_eq_sum_rowWeights {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    holant P.palette code =
      ∑ assignment : Fin code.edgeCount → Fin d,
        (P.rowWeights code assignment).prod := by
  simp [holant, Presentation.rowWeights, List.prod_append]

/-- Every coordinate of a Holant value has an explicit shared denominator
and a fixed-base exponential numerator bound. The assignment count appears
only as a multiplicative factor. -/
theorem Presentation.coordinateBound_holant {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues P.fieldPaletteValues)) ^
        (code.left.length + code.right.length + 1))
      (d ^ code.edgeCount *
        (commonNumeratorBound (P.heightValues P.fieldPaletteValues) *
          (P.dimension * commonNumeratorBound
            (P.heightValues P.fieldPaletteValues)) ^
            (code.left.length + code.right.length)))
      (holant P.palette code) := by
  classical
  let weights := P.fieldPaletteValues
  let values := P.heightValues weights
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let m := code.left.length + code.right.length
  have hproduct (assignment : Fin code.edgeCount → Fin d) :
      P.CoordinateBound (D ^ (m + 1))
        (B * (P.dimension * B) ^ m)
        (P.rowWeights code assignment).prod := by
    have h := P.coordinateBound_listProd weights
      (P.rowWeights code assignment)
      (fun x hx => P.rowWeights_mem code assignment hx)
    simpa only [P.rowWeights_length] using h
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin code.edgeCount → Fin d))
    (fun assignment => (P.rowWeights code assignment).prod)
    (D ^ (m + 1)) (B * (P.dimension * B) ^ m)
    (pow_pos (commonDenominator_pos values) _)
    (by intro assignment _; exact hproduct assignment)
  rw [P.holant_eq_sum_rowWeights]
  simpa only [Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] using hsum

/-- A uniform height bound on all coordinates gives a direct bound on the
statement's exact rational-coordinate output encoding. -/
theorem Presentation.encodeValue_length_le_of_coordinateHeight {d : ℕ}
    (P : Presentation d) (x : P.K) (height : ℕ)
    (hheight : ∀ i : Fin P.dimension,
      ratHeight (P.coordinates x i) ≤ height) :
    (encodeValue P x).length ≤
      2 + P.dimension * (5 + 2 * Nat.size height) := by
  rw [encodeValue_length]
  rw [List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_def]
  have hsum :
      (Finset.univ : Finset (Fin P.dimension)).sum
        (fun i => 1 + (encodeRat (P.coordinates x i)).length) ≤
      (Finset.univ : Finset (Fin P.dimension)).sum
        (fun _ => 5 + 2 * Nat.size height) := by
    apply Finset.sum_le_sum
    intro i _
    have hrat := encodeRat_length_le_height (P.coordinates x i)
    have hsize := Nat.size_le_size (hheight i)
    omega
  simp only [Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simpa using Nat.add_le_add_left hsum 2

/-- Fixed base dominating the common rational denominator, initial
numerators and one multiplication step in this presentation. -/
noncomputable def Presentation.heightBase {d : ℕ}
    (P : Presentation d) : ℕ :=
  let values := P.heightValues P.fieldPaletteValues
  let B := commonNumeratorBound values
  max 1 (max (commonDenominator values) (max B (P.dimension * B)))

theorem Presentation.heightBase_denominator_le {d : ℕ}
    (P : Presentation d) :
    commonDenominator (P.heightValues P.fieldPaletteValues) ≤
      P.heightBase := by
  unfold Presentation.heightBase
  exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

theorem Presentation.heightBase_numerator_le {d : ℕ}
    (P : Presentation d) :
    commonNumeratorBound (P.heightValues P.fieldPaletteValues) ≤
      P.heightBase := by
  unfold Presentation.heightBase
  exact (Nat.le_max_left _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem Presentation.heightBase_step_le {d : ℕ}
    (P : Presentation d) :
    P.dimension * commonNumeratorBound
      (P.heightValues P.fieldPaletteValues) ≤
      P.heightBase := by
  unfold Presentation.heightBase
  exact (Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- The exact coordinate encoding of an arbitrary Holant code is controlled
by its assignment count and row count, with all other constants fixed by
the presentation. -/
theorem Presentation.encodeValue_holant_length_le {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    (encodeValue P (holant P.palette code)).length ≤
      2 + P.dimension *
        (5 + 2 * Nat.size
          (max
            (d ^ code.edgeCount *
              (commonNumeratorBound
                (P.heightValues P.fieldPaletteValues) *
                (P.dimension * commonNumeratorBound
                  (P.heightValues P.fieldPaletteValues)) ^
                  (code.left.length + code.right.length)))
            ((commonDenominator
              (P.heightValues P.fieldPaletteValues)) ^
              (code.left.length + code.right.length + 1)))) := by
  let values := P.heightValues P.fieldPaletteValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let m := code.left.length + code.right.length
  let H := max (d ^ code.edgeCount * (B * (P.dimension * B) ^ m))
    (D ^ (m + 1))
  have hb := P.coordinateBound_holant code
  apply P.encodeValue_length_le_of_coordinateHeight
    (holant P.palette code) H
  intro i
  obtain ⟨numerator, hcoord, hnum⟩ := hb.coordinates i
  rw [hcoord]
  exact (ratHeight_divInt_le numerator (D ^ (m + 1))
    hb.denominator_pos).trans
    (max_le_max hnum (le_refl _))

/-- Every output coordinate has height bounded by one fixed-base power
times the number of edge assignments. -/
theorem Presentation.holant_coordinate_height_le {d : ℕ}
    (P : Presentation d) (code : RawCode)
    (i : Fin P.dimension) :
    ratHeight (P.coordinates (holant P.palette code) i) ≤
      (d ^ code.edgeCount + 1) *
        P.heightBase ^ (code.left.length + code.right.length + 1) := by
  let values := P.heightValues P.fieldPaletteValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := P.heightBase
  let m := code.left.length + code.right.length
  have hb := P.coordinateBound_holant code
  obtain ⟨numerator, hcoord, hnum⟩ := hb.coordinates i
  have hB : B ≤ C := P.heightBase_numerator_le
  have hstep : P.dimension * B ≤ C := P.heightBase_step_le
  have hD : D ≤ C := P.heightBase_denominator_le
  have hprod : B * (P.dimension * B) ^ m ≤ C ^ (m + 1) := by
    calc
      B * (P.dimension * B) ^ m ≤ C * C ^ m :=
        Nat.mul_le_mul hB (Nat.pow_le_pow_left hstep _)
      _ = C ^ (m + 1) := by rw [pow_succ]; ring
  have hfirst :
      d ^ code.edgeCount * (B * (P.dimension * B) ^ m) ≤
        (d ^ code.edgeCount + 1) * C ^ (m + 1) := by
    calc
      d ^ code.edgeCount * (B * (P.dimension * B) ^ m) ≤
          d ^ code.edgeCount * C ^ (m + 1) :=
        Nat.mul_le_mul_left _ hprod
      _ ≤ (d ^ code.edgeCount + 1) * C ^ (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hsecond : D ^ (m + 1) ≤
      (d ^ code.edgeCount + 1) * C ^ (m + 1) := by
    calc
      D ^ (m + 1) ≤ C ^ (m + 1) := Nat.pow_le_pow_left hD _
      _ ≤ (d ^ code.edgeCount + 1) * C ^ (m + 1) :=
        le_mul_of_one_le_left' (Nat.succ_le_succ (Nat.zero_le _))
  rw [hcoord]
  exact (ratHeight_divInt_le numerator (D ^ (m + 1))
    hb.denominator_pos).trans
    (max_le (hnum.trans hfirst) hsecond)

/-- A fixed presentation gives a linear bit-length bound in edge count and
row count, before any input-validity hypothesis is used. -/
theorem Presentation.encodeValue_holant_length_le_counts {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    (encodeValue P (holant P.palette code)).length ≤
      2 + P.dimension *
        (5 + 2 * (code.edgeCount * Nat.size d +
          (code.left.length + code.right.length + 1) *
            Nat.size P.heightBase + 3)) := by
  let C := P.heightBase
  let m := code.left.length + code.right.length
  let H := (d ^ code.edgeCount + 1) * C ^ (m + 1)
  have hcoordinates : ∀ i : Fin P.dimension,
      ratHeight (P.coordinates (holant P.palette code) i) ≤ H :=
    fun i => P.holant_coordinate_height_le code i
  have hvalue := P.encodeValue_length_le_of_coordinateHeight
    (holant P.palette code) H hcoordinates
  have hmul := natBitEncoding_size_mul_le
    (d ^ code.edgeCount + 1) (C ^ (m + 1))
  have hsucc := natBitEncoding_size_succ_le (d ^ code.edgeCount)
  simp only [natBitEncoding_size_eq_natSize] at hmul hsucc
  have hpowD := natSize_pow_le d code.edgeCount
  have hpowC := natSize_pow_le C (m + 1)
  have hsize : Nat.size H ≤
      code.edgeCount * Nat.size d +
        (m + 1) * Nat.size C + 3 := by
    dsimp only [H]
    omega
  have hfactor :
      5 + 2 * Nat.size H ≤
        5 + 2 * (code.edgeCount * Nat.size d +
          (m + 1) * Nat.size C + 3) := by omega
  change (encodeValue P (holant P.palette code)).length ≤
    2 + P.dimension *
      (5 + 2 * (code.edgeCount * Nat.size d +
        (m + 1) * Nat.size C + 3))
  exact hvalue.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension hfactor) 2)

/-- For every fixed finite-dimensional presentation, the exact output
encoding has length linear in the serialized size of a valid input. -/
theorem Presentation.encodeValue_holant_length_le_input_size {d : ℕ}
    (P : Presentation d) (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    (encodeValue P (holant P.palette code)).length ≤
      2 + P.dimension *
        (5 + 2 * ((encodeRawCode code).length *
          (Nat.size d + Nat.size P.heightBase) +
          Nat.size P.heightBase + 3)) := by
  let C := P.heightBase
  let L := (encodeRawCode code).length
  let m := code.left.length + code.right.length
  have hbound := P.encodeValue_holant_length_le_counts code
  have hedge := edgeCount_le_encodeRawCode_length P.palette code hwell
  have hrows := vertexRows_le_encodeRawCode_length code
  have hedgeMul := Nat.mul_le_mul_right (Nat.size d) hedge
  have hrowsMul := Nat.mul_le_mul_right (Nat.size C)
    (Nat.add_le_add_right hrows 1)
  have hinside :
      code.edgeCount * Nat.size d + (m + 1) * Nat.size C + 3 ≤
        L * (Nat.size d + Nat.size C) + Nat.size C + 3 := by
    calc
      code.edgeCount * Nat.size d + (m + 1) * Nat.size C + 3 ≤
          L * Nat.size d + (L + 1) * Nat.size C + 3 := by
        change code.edgeCount * Nat.size d ≤ L * Nat.size d at hedgeMul
        change (m + 1) * Nat.size C ≤ (L + 1) * Nat.size C at hrowsMul
        omega
      _ = L * (Nat.size d + Nat.size C) + Nat.size C + 3 := by ring
  have hfactor :
      5 + 2 * (code.edgeCount * Nat.size d +
        (m + 1) * Nat.size C + 3) ≤
      5 + 2 * (L * (Nat.size d + Nat.size C) +
        Nat.size C + 3) := by omega
  change (encodeValue P (holant P.palette code)).length ≤
    2 + P.dimension *
      (5 + 2 * (L * (Nat.size d + Nat.size C) +
        Nat.size C + 3))
  exact hbound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension hfactor) 2)

/-- The input type in the dichotomy carries the required validity proof,
so the fixed-field response length bound needs no extra premise there. -/
theorem Presentation.encodeValue_holant_length_le_planeInput {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (encodeValue P (holant P.palette input.val)).length ≤
      2 + P.dimension *
        (5 + 2 * ((encodePlaneInput P input).length *
          (Nat.size d + Nat.size P.heightBase) +
          Nat.size P.heightBase + 3)) := by
  simpa only [encodePlaneInput_length] using
    P.encodeValue_holant_length_le_input_size
      input.val input.property.1

end Undec.Core.Holant.Statement
