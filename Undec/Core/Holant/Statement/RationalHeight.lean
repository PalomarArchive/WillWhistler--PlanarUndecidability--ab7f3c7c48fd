module

public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Encoding.Basic

/-!
# Exact rational height bounds

The statement serializes a rational through its reduced numerator and
denominator. These lemmas bound those components after exact arithmetic.
They are the scalar arithmetic substrate for output-size bounds in a fixed
finite-dimensional coefficient field.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Maximum of the absolute numerator and positive denominator. -/
def ratHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem ratHeight_pos (q : ℚ) : 0 < ratHeight q :=
  lt_of_lt_of_le q.pos (Nat.le_max_right _ _)

theorem num_natAbs_le_ratHeight (q : ℚ) : q.num.natAbs ≤ ratHeight q :=
  Nat.le_max_left _ _

theorem den_le_ratHeight (q : ℚ) : q.den ≤ ratHeight q :=
  Nat.le_max_right _ _

/-- Reducing a fraction cannot increase its numerator magnitude or its
positive denominator. -/
theorem ratHeight_divInt_le (numerator : ℤ) (denominator : ℕ)
    (hden : 0 < denominator) :
    ratHeight (Rat.divInt numerator (denominator : ℤ)) ≤
      max numerator.natAbs denominator := by
  let q : ℚ := Rat.divInt numerator (denominator : ℤ)
  have hnonzero : (denominator : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hden)
  obtain ⟨factor, hnum, hdenom⟩ :=
    Rat.exists_eq_mul_div_num_and_eq_mul_div_den numerator hnonzero
  rw [← Rat.divInt_eq_div] at hnum hdenom
  have hfactorPos : 0 < factor := by
    apply (mul_pos_iff_of_pos_right
      (show (0 : ℤ) < (q.den : ℤ) by exact_mod_cast q.pos)).mp
    rw [← hdenom]
    exact_mod_cast hden
  have hfactorAbs : 1 ≤ factor.natAbs :=
    Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr (ne_of_gt hfactorPos))
  have hnumBound : q.num.natAbs ≤ numerator.natAbs := by
    rw [hnum, Int.natAbs_mul]
    exact le_mul_of_one_le_left' hfactorAbs
  have hdenEq : denominator = factor.natAbs * q.den := by
    have h := congrArg Int.natAbs hdenom
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h
  have hdenBound : q.den ≤ denominator := by
    rw [hdenEq]
    exact le_mul_of_one_le_left' hfactorAbs
  exact max_le_max hnumBound hdenBound

/-- Height grows multiplicatively under rational multiplication. -/
theorem ratHeight_mul_le (left right : ℚ) :
    ratHeight (left * right) ≤
      ratHeight left * ratHeight right := by
  have hformula : left * right =
      Rat.divInt (left.num * right.num)
        ((left.den * right.den : ℕ) : ℤ) := by
    rw [Rat.mul_eq_mkRat, Rat.mkRat_eq_divInt]
  rw [hformula]
  have hbound := ratHeight_divInt_le
    (left.num * right.num) (left.den * right.den)
    (Nat.mul_pos left.pos right.pos)
  apply hbound.trans
  apply max_le
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (num_natAbs_le_ratHeight left)
      (num_natAbs_le_ratHeight right)
  · exact (Nat.mul_le_mul (den_le_ratHeight left)
      (den_le_ratHeight right))

/-- Inverting a nonzero rational swaps numerator magnitude and
denominator; the zero convention also cannot increase height. -/
theorem ratHeight_inv_le (q : ℚ) :
    ratHeight q⁻¹ ≤ ratHeight q := by
  by_cases hzero : q = 0
  · subst q
    simp [ratHeight]
  · have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hzero
    unfold ratHeight
    rw [Rat.num_inv, Rat.den_inv, ite_eq_right hnum]
    simp [Int.natAbs_mul, Int.natAbs_sign, hnum, max_comm]

/-- Division has the same multiplicative height bound as multiplication,
including the zero-divisor convention. -/
theorem ratHeight_div_le (left right : ℚ) :
    ratHeight (left / right) ≤
      ratHeight left * ratHeight right := by
  rw [div_eq_mul_inv]
  exact (ratHeight_mul_le left right⁻¹).trans
    (Nat.mul_le_mul_left _ (ratHeight_inv_le right))

/-- A rational sum has at most one carry of growth beyond the product of
the input heights. This coarse estimate is useful for bounded fan-in
arithmetic; a common-denominator bound is needed for large Holant sums. -/
theorem ratHeight_add_le (left right : ℚ) :
    ratHeight (left + right) ≤
      2 * ratHeight left * ratHeight right := by
  have hformula : left + right =
      Rat.divInt (left.num * right.den + left.den * right.num)
        ((left.den * right.den : ℕ) : ℤ) := by
    rw [Rat.add_num_den]
    congr 1
  rw [hformula]
  have hbound := ratHeight_divInt_le
    (left.num * right.den + left.den * right.num)
    (left.den * right.den) (Nat.mul_pos left.pos right.pos)
  apply hbound.trans
  apply max_le
  · have hsum :
        (left.num * right.den + left.den * right.num).natAbs ≤
          left.num.natAbs * right.den +
            left.den * right.num.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_add_le
        (left.num * right.den) (left.den * right.num)
    have hfirst := Nat.mul_le_mul
      (num_natAbs_le_ratHeight left) (den_le_ratHeight right)
    have hsecond := Nat.mul_le_mul
      (den_le_ratHeight left) (num_natAbs_le_ratHeight right)
    calc
      (left.num * right.den + left.den * right.num).natAbs ≤
          left.num.natAbs * right.den +
            left.den * right.num.natAbs := hsum
      _ ≤ ratHeight left * ratHeight right +
          ratHeight left * ratHeight right := by omega
      _ = 2 * ratHeight left * ratHeight right := by ring
  · have h := Nat.mul_le_mul (den_le_ratHeight left)
      (den_le_ratHeight right)
    calc
      left.den * right.den ≤ ratHeight left * ratHeight right := h
      _ ≤ ratHeight left * ratHeight right +
          ratHeight left * ratHeight right := Nat.le_add_right _ _
      _ = 2 * ratHeight left * ratHeight right := by ring

theorem ratHeight_neg (q : ℚ) : ratHeight (-q) = ratHeight q := by
  simp [ratHeight]

/-- Subtraction obeys the same coarse height bound as addition. -/
theorem ratHeight_sub_le (left right : ℚ) :
    ratHeight (left - right) ≤
      2 * ratHeight left * ratHeight right := by
  rw [sub_eq_add_neg]
  simpa only [ratHeight_neg] using ratHeight_add_le left (-right)

/-- A finite sum of rational numbers with height at most `bound` has
height bounded by a fixed power of `2 * bound`. For a fixed number of terms
this is polynomial in the input heights. -/
theorem ratHeight_finset_sum_le_pow {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (bound : ℕ)
    (hbound : ∀ i ∈ s, ratHeight (f i) ≤ bound) :
    ratHeight (∑ i ∈ s, f i) ≤ (2 * bound) ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [ratHeight]
  | @insert i s hi ih =>
      have hhead : ratHeight (f i) ≤ bound :=
        hbound i (Finset.mem_insert_self i s)
      have htail : ∀ j ∈ s, ratHeight (f j) ≤ bound := by
        intro j hj
        exact hbound j (Finset.mem_insert_of_mem hj)
      have hsum := ih htail
      have hmul := Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 hhead) hsum
      calc
        ratHeight (∑ j ∈ insert i s, f j) =
            ratHeight (f i + ∑ j ∈ s, f j) := by
          rw [Finset.sum_insert hi]
        _ ≤ 2 * ratHeight (f i) *
              ratHeight (∑ j ∈ s, f j) :=
          ratHeight_add_le _ _
        _ ≤ (2 * bound) * (2 * bound) ^ s.card := hmul
        _ = (2 * bound) ^ (insert i s).card := by
          simp [hi, pow_succ, mul_comm]

/-- Summing fractions already expressed with one common denominator costs
only the number of summands in numerator magnitude. This avoids an
exponential loss from applying the binary addition bound repeatedly. -/
theorem sum_divInt_eq {ι : Type} (s : Finset ι)
    (numerator : ι → ℤ) (denominator : ℕ) :
    (∑ i ∈ s, Rat.divInt (numerator i) (denominator : ℤ)) =
      Rat.divInt (∑ i ∈ s, numerator i) (denominator : ℤ) := by
  simp only [Rat.divInt_eq_div, ← Finset.sum_div, ← Int.cast_sum]

theorem ratHeight_sum_divInt_le {ι : Type} (s : Finset ι)
    (numerator : ι → ℤ) (denominator bound : ℕ)
    (hden : 0 < denominator)
    (hnum : ∀ i ∈ s, (numerator i).natAbs ≤ bound) :
    ratHeight (∑ i ∈ s,
      Rat.divInt (numerator i) (denominator : ℤ)) ≤
      max (s.card * bound) denominator := by
  rw [sum_divInt_eq]
  have hraw := ratHeight_divInt_le
    (∑ i ∈ s, numerator i) denominator hden
  apply hraw.trans
  apply max_le_max_right
  calc
    (∑ i ∈ s, numerator i).natAbs ≤
        ∑ i ∈ s, (numerator i).natAbs :=
      Int.natAbs_sum_le s numerator
    _ ≤ ∑ i ∈ s, bound := by
      apply Finset.sum_le_sum
      intro i hi
      exact hnum i hi
    _ = s.card * bound := by simp

/-- Products of fractions with a shared denominator retain a shared
denominator of fixed degree. This is the form used for one Holant summand. -/
theorem prod_divInt_eq {ι : Type} (s : Finset ι)
    (numerator : ι → ℤ) (denominator : ℕ) :
    (∏ i ∈ s, Rat.divInt (numerator i) (denominator : ℤ)) =
      Rat.divInt (∏ i ∈ s, numerator i)
        ((denominator ^ s.card : ℕ) : ℤ) := by
  simp only [Rat.divInt_eq_div]
  rw [Finset.prod_div_distrib]
  simp only [← Int.cast_prod, Finset.prod_const]
  norm_cast

/-- If all numerators are bounded by one fixed magnitude, the numerator
of their product is bounded by the corresponding power. -/
theorem natAbs_prod_le_pow {ι : Type} (s : Finset ι)
    (numerator : ι → ℤ) (bound : ℕ)
    (hnum : ∀ i ∈ s, (numerator i).natAbs ≤ bound) :
    (∏ i ∈ s, numerator i).natAbs ≤ bound ^ s.card := by
  have hprod : (∏ i ∈ s, numerator i).natAbs =
      ∏ i ∈ s, (numerator i).natAbs :=
    map_prod Int.natAbsHom numerator s
  rw [hprod]
  calc
    (∏ i ∈ s, (numerator i).natAbs) ≤
        ∏ i ∈ s, bound := by
      apply Finset.prod_le_prod
      intro i hi
      exact hnum i hi
    _ = bound ^ s.card := by simp

/-- Matrix-style dot products of two fractions with shared denominators
again have one shared denominator, with numerator growth proportional to
the number of coordinates. -/
theorem sum_mul_divInt_eq_and_bound {ι : Type} (s : Finset ι)
    (left right : ι → ℤ) (leftDen rightDen leftBound rightBound : ℕ)
    (hleft : ∀ i ∈ s, (left i).natAbs ≤ leftBound)
    (hright : ∀ i ∈ s, (right i).natAbs ≤ rightBound) :
    (∑ i ∈ s,
      Rat.divInt (left i) (leftDen : ℤ) *
        Rat.divInt (right i) (rightDen : ℤ)) =
      Rat.divInt (∑ i ∈ s, left i * right i)
        ((leftDen * rightDen : ℕ) : ℤ) ∧
    (∑ i ∈ s, left i * right i).natAbs ≤
      s.card * leftBound * rightBound := by
  constructor
  · simp_rw [Rat.divInt_mul_divInt]
    simpa only [Nat.cast_mul] using
      sum_divInt_eq s (fun i => left i * right i)
        (leftDen * rightDen)
  · calc
      (∑ i ∈ s, left i * right i).natAbs ≤
          ∑ i ∈ s, (left i * right i).natAbs :=
        Int.natAbs_sum_le s _
      _ ≤ ∑ i ∈ s, leftBound * rightBound := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hleft i hi) (hright i hi)
      _ = s.card * leftBound * rightBound := by
        simp [mul_assoc]

/-- Every rational can be written over a positive multiple of its reduced
denominator. The new numerator grows by at most that multiple. -/
theorem rat_eq_divInt_common_denominator (q : ℚ) (denominator : ℕ)
    (hpos : 0 < denominator) (hdiv : q.den ∣ denominator) :
    q = Rat.divInt
      (q.num * ((denominator / q.den : ℕ) : ℤ))
      (denominator : ℤ) ∧
    (q.num * ((denominator / q.den : ℕ) : ℤ)).natAbs ≤
      ratHeight q * denominator := by
  have hfactorPos : 0 < denominator / q.den :=
    Nat.div_pos (Nat.le_of_dvd hpos hdiv) q.pos
  have hfactorNe : (denominator / q.den : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hfactorPos)
  have hdenEq : (q.den : ℤ) *
      ((denominator / q.den : ℕ) : ℤ) = (denominator : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdiv)
  constructor
  · calc
      q = Rat.divInt q.num q.den := (Rat.num_divInt_den q).symm
      _ = Rat.divInt
            (q.num * ((denominator / q.den : ℕ) : ℤ))
            ((q.den : ℤ) * ((denominator / q.den : ℕ) : ℤ)) := by
          exact (Rat.divInt_mul_right hfactorNe).symm
      _ = Rat.divInt
            (q.num * ((denominator / q.den : ℕ) : ℤ))
            (denominator : ℤ) := by rw [hdenEq]
  · rw [Int.natAbs_mul]
    simpa only [Int.natAbs_natCast] using
      (Nat.mul_le_mul
        (num_natAbs_le_ratHeight q)
        (Nat.div_le_self denominator q.den))

/-- A positive common denominator for any finite family of rationals. -/
def commonDenominator (values : Finset ℚ) : ℕ :=
  ∏ q ∈ values, q.den

theorem commonDenominator_pos (values : Finset ℚ) :
    0 < commonDenominator values := by
  unfold commonDenominator
  exact Finset.prod_pos (fun q _ => q.pos)

theorem den_dvd_commonDenominator (values : Finset ℚ)
    {q : ℚ} (hq : q ∈ values) :
    q.den ∣ commonDenominator values := by
  unfold commonDenominator
  exact Finset.dvd_prod_of_mem (fun q : ℚ => q.den) hq

/-- Every member of a finite rational family has an exact integral
numerator over its shared denominator. -/
theorem rat_eq_divInt_commonDenominator (values : Finset ℚ)
    {q : ℚ} (hq : q ∈ values) :
    q = Rat.divInt
      (q.num * ((commonDenominator values / q.den : ℕ) : ℤ))
      (commonDenominator values : ℤ) ∧
    (q.num * ((commonDenominator values / q.den : ℕ) : ℤ)).natAbs ≤
      ratHeight q * commonDenominator values :=
  rat_eq_divInt_common_denominator q (commonDenominator values)
    (commonDenominator_pos values)
    (den_dvd_commonDenominator values hq)

/-- Integral numerator of a rational over the denominator chosen for a
fixed finite family. -/
def commonNumerator (values : Finset ℚ) (q : ℚ) : ℤ :=
  q.num * ((commonDenominator values / q.den : ℕ) : ℤ)

theorem commonNumerator_eq (values : Finset ℚ)
    {q : ℚ} (hq : q ∈ values) :
    Rat.divInt (commonNumerator values q)
      (commonDenominator values : ℤ) = q :=
  (rat_eq_divInt_commonDenominator values hq).1.symm

/-- A fixed positive magnitude bound for every numerator in the palette. -/
def commonNumeratorBound (values : Finset ℚ) : ℕ :=
  max 1 (values.sup ratHeight) * commonDenominator values

theorem commonDenominator_le_numeratorBound (values : Finset ℚ) :
    commonDenominator values ≤ commonNumeratorBound values := by
  unfold commonNumeratorBound
  exact le_mul_of_one_le_left' (Nat.le_max_left _ _)

theorem commonNumeratorBound_pos (values : Finset ℚ) :
    0 < commonNumeratorBound values :=
  lt_of_lt_of_le (commonDenominator_pos values)
    (commonDenominator_le_numeratorBound values)

theorem commonNumerator_natAbs_le (values : Finset ℚ)
    {q : ℚ} (hq : q ∈ values) :
    (commonNumerator values q).natAbs ≤
      commonNumeratorBound values := by
  have hraw := (rat_eq_divInt_commonDenominator values hq).2
  have hsup : ratHeight q ≤ values.sup ratHeight :=
    Finset.le_sup hq
  unfold commonNumeratorBound
  exact hraw.trans (Nat.mul_le_mul_right _
    (hsup.trans (Nat.le_max_right _ _)))

/-- A finite sum of finite products of weights from one fixed rational
family has height bounded by a common denominator power and the number of
summands. The size of an assignment set enters only as a multiplicative
factor, so its binary length is the relevant cost. -/
theorem ratHeight_sum_products_le
    {Assignment Vertex : Type}
    [Fintype Assignment] [Fintype Vertex]
    (values : Finset ℚ) (weight : Assignment → Vertex → ℚ)
    (hweight : ∀ assignment vertex,
      weight assignment vertex ∈ values) :
    ratHeight (∑ assignment : Assignment,
      ∏ vertex : Vertex, weight assignment vertex) ≤
      max
        (Fintype.card Assignment *
          (commonNumeratorBound values) ^ Fintype.card Vertex)
        ((commonDenominator values) ^ Fintype.card Vertex) := by
  classical
  let D := commonDenominator values
  let numerator (assignment : Assignment) (vertex : Vertex) : ℤ :=
    commonNumerator values (weight assignment vertex)
  have hproduct (assignment : Assignment) :
      (∏ vertex : Vertex, weight assignment vertex) =
        Rat.divInt (∏ vertex : Vertex, numerator assignment vertex)
          ((D ^ Fintype.card Vertex : ℕ) : ℤ) := by
    calc
      (∏ vertex : Vertex, weight assignment vertex) =
          ∏ vertex : Vertex,
            Rat.divInt (numerator assignment vertex) (D : ℤ) := by
        apply Finset.prod_congr rfl
        intro vertex _
        exact (commonNumerator_eq values
          (hweight assignment vertex)).symm
      _ = Rat.divInt (∏ vertex : Vertex, numerator assignment vertex)
            ((D ^ Fintype.card Vertex : ℕ) : ℤ) := by
        simpa [D] using prod_divInt_eq
          (Finset.univ : Finset Vertex) (numerator assignment) D
  have hsum :
      (∑ assignment : Assignment,
        ∏ vertex : Vertex, weight assignment vertex) =
        ∑ assignment : Assignment,
          Rat.divInt (∏ vertex : Vertex, numerator assignment vertex)
            ((D ^ Fintype.card Vertex : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro assignment _
    exact hproduct assignment
  rw [hsum]
  have hnum (assignment : Assignment) :
      (∏ vertex : Vertex, numerator assignment vertex).natAbs ≤
        (commonNumeratorBound values) ^ Fintype.card Vertex := by
    apply natAbs_prod_le_pow (Finset.univ : Finset Vertex)
      (numerator assignment)
    intro vertex _
    exact commonNumerator_natAbs_le values
      (hweight assignment vertex)
  have hbound := ratHeight_sum_divInt_le
    (Finset.univ : Finset Assignment)
    (fun assignment => ∏ vertex : Vertex, numerator assignment vertex)
    (D ^ Fintype.card Vertex)
    ((commonNumeratorBound values) ^ Fintype.card Vertex)
    (pow_pos (commonDenominator_pos values) _)
    (by intro assignment _; exact hnum assignment)
  simpa [D] using hbound

/-- The exact statement encoding of a rational has two binary magnitudes
and constant framing overhead. -/
theorem encodeRat_length_le_height (q : ℚ) :
    (encodeRat q).length ≤ 4 + 2 * Nat.size (ratHeight q) := by
  have hnat (n : ℕ) : (encodeNat n).length = Nat.size n := by
    simpa [encodeNat_length] using natBitEncoding_size_eq_natSize n
  have hnum := Nat.size_le_size (num_natAbs_le_ratHeight q)
  have hden := Nat.size_le_size (den_le_ratHeight q)
  rw [encodeRat_length, encodeInt_length, hnat, hnat]
  omega

/-- The exact binary rational output of a finite sum of products grows
linearly in the number of factors and in the binary length of the number
of summands, for a fixed finite palette of weights. -/
theorem encodeRat_sum_products_length_le
    {Assignment Vertex : Type}
    [Fintype Assignment] [Fintype Vertex]
    (values : Finset ℚ) (weight : Assignment → Vertex → ℚ)
    (hweight : ∀ assignment vertex,
      weight assignment vertex ∈ values) :
    (encodeRat (∑ assignment : Assignment,
      ∏ vertex : Vertex, weight assignment vertex)).length ≤
      4 + 2 * (Nat.size (Fintype.card Assignment) +
        Fintype.card Vertex * Nat.size (commonNumeratorBound values) + 2) := by
  let value : ℚ := ∑ assignment : Assignment,
    ∏ vertex : Vertex, weight assignment vertex
  let B := commonNumeratorBound values
  have hheight := ratHeight_sum_products_le values weight hweight
  have hDB : commonDenominator values ≤ B :=
    commonDenominator_le_numeratorBound values
  have hheight' : ratHeight value ≤
      (Fintype.card Assignment + 1) * B ^ Fintype.card Vertex := by
    apply hheight.trans
    apply max_le
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · calc
        commonDenominator values ^ Fintype.card Vertex ≤
            B ^ Fintype.card Vertex :=
          Nat.pow_le_pow_left hDB _
        _ ≤ (Fintype.card Assignment + 1) *
            B ^ Fintype.card Vertex :=
          le_mul_of_one_le_left' (Nat.succ_le_succ (Nat.zero_le _))
  have hsize := Nat.size_le_size hheight'
  have hmul := natBitEncoding_size_mul_le
    (Fintype.card Assignment + 1) (B ^ Fintype.card Vertex)
  have hsucc := natBitEncoding_size_succ_le
    (Fintype.card Assignment)
  simp only [natBitEncoding_size_eq_natSize] at hmul hsucc
  have hpow := natSize_pow_le B (Fintype.card Vertex)
  have hrat := encodeRat_length_le_height value
  change (encodeRat value).length ≤
    4 + 2 * (Nat.size (Fintype.card Assignment) +
      Fintype.card Vertex * Nat.size B + 2)
  omega

end Undec.Core.Holant.Statement
