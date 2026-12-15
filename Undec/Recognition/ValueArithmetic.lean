module

public import Undec.Recognition.ExactValues

/-! Primitive-recursive integer and integer-pair arithmetic. -/

@[expose] public section

namespace Undec.Recognition

private def difference (a b : ℕ) : ℤ := (a : ℤ) - (b : ℤ)

private theorem encode_nonneg (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

private theorem encode_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

private theorem difference_primrec : Primrec₂ difference := by
  open Primrec in
  let encoded (ab : ℕ × ℕ) :=
    if ab.2 - ab.1 = 0 then 2 * (ab.1 - ab.2) else 2 * (ab.2 - ab.1 - 1) + 1
  have negative : Primrec fun ab : ℕ × ℕ => ab.2 - ab.1 := nat_sub.comp snd fst
  have code : Primrec encoded :=
    Primrec.ite (Primrec.eq.comp negative (const 0))
      (nat_mul.comp (const 2) (nat_sub.comp fst snd))
      (succ.comp (nat_mul.comp (const 2) (nat_sub.comp negative (const 1))))
  refine ((Primrec.ofNat ℤ).comp code).to₂.of_eq fun a b => ?_
  have heq : encoded (a, b) = Encodable.encode (difference a b) := by
    rw [show difference a b = Int.subNatNat a b from Int.subNatNat_eq_coe.symm]
    unfold Int.subNatNat encoded
    cases b - a with
    | zero => simp only [ite_true, encode_nonneg]
    | succ k => simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, encode_neg]
  rw [heq, Denumerable.ofNat_encode]

private def intParts (x : ℤ) : ℕ × ℕ :=
  let code := Encodable.encode x
  if code % 2 = 0 then (code / 2, 0) else (0, code / 2 + 1)

private theorem intParts_primrec : Primrec intParts := by
  open Primrec in
  have half : Primrec fun x : ℤ => Encodable.encode x / 2 := nat_div.comp Primrec.encode (const 2)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (half.pair (const 0)) ((const 0).pair (succ.comp half))

@[simp] private theorem intParts_ofNat (n : ℕ) : intParts (Int.ofNat n) = (n, 0) := by
  have even : 2 * n % 2 = 0 := by omega
  have half : 2 * n / 2 = n := by omega
  simp only [intParts, encode_nonneg, even, ite_true, half]

@[simp] private theorem intParts_negSucc (n : ℕ) : intParts (Int.negSucc n) = (0, n + 1) := by
  have odd : (2 * n + 1) % 2 ≠ 0 := by omega
  have half : (2 * n + 1) / 2 = n := by omega
  simp only [intParts, encode_neg, odd, ite_false, half]

private theorem intParts_correct (x : ℤ) : difference (intParts x).1 (intParts x).2 = x := by
  cases x with
  | ofNat n => rw [intParts_ofNat]; simp [difference]
  | negSucc n => rw [intParts_negSucc]; simp [difference, Int.negSucc_eq]

theorem intAdd_primrec : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have pos : Primrec fun a : ℤ => (intParts a).1 := fst.comp intParts_primrec
  have neg : Primrec fun a : ℤ => (intParts a).2 := snd.comp intParts_primrec
  refine (difference_primrec.comp (nat_add.comp (pos.comp fst) (pos.comp snd))
    (nat_add.comp (neg.comp fst) (neg.comp snd))).to₂.of_eq fun a b => ?_
  conv_rhs => rw [← intParts_correct a, ← intParts_correct b]
  simp only [difference, Nat.cast_add]
  ring

theorem intMul_primrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have pos : Primrec fun a : ℤ => (intParts a).1 := fst.comp intParts_primrec
  have neg : Primrec fun a : ℤ => (intParts a).2 := snd.comp intParts_primrec
  refine (difference_primrec.comp
    (nat_add.comp (nat_mul.comp (pos.comp fst) (pos.comp snd))
      (nat_mul.comp (neg.comp fst) (neg.comp snd)))
    (nat_add.comp (nat_mul.comp (pos.comp fst) (neg.comp snd))
      (nat_mul.comp (neg.comp fst) (pos.comp snd)))).to₂.of_eq fun a b => ?_
  conv_rhs => rw [← intParts_correct a, ← intParts_correct b]
  simp only [difference, Nat.cast_add, Nat.cast_mul]
  ring

theorem intNatCast_primrec : Primrec (fun n : ℕ => (n : ℤ)) :=
  (difference_primrec.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp [difference]

theorem intNatAbs_primrec : Primrec Int.natAbs :=
  (Primrec.nat_add.comp (Primrec.fst.comp intParts_primrec) (Primrec.snd.comp intParts_primrec)).of_eq
    fun z => by
      cases z with
      | ofNat n => rw [intParts_ofNat]; exact Nat.add_zero n
      | negSucc n => rw [intParts_negSucc]; exact Nat.zero_add (n + 1)

/-- Euclidean division by a natural is primitive recursive with the given integer encoding. -/
theorem intDivNat_primrec : Primrec₂ (fun z : ℤ => fun d : ℕ => z / (d : ℤ)) := by
  open Primrec in
  let input := ℤ × ℕ
  have pos : Primrec (fun p : input => (intParts p.1).1) := fst.comp (intParts_primrec.comp fst)
  have neg : Primrec (fun p : input => (intParts p.1).2) := snd.comp (intParts_primrec.comp fst)
  have zeroDivisor : PrimrecPred (fun p : input => p.2 = 0) := Primrec.eq.comp snd (const 0)
  have positiveValue := intNatCast_primrec.comp (nat_div.comp pos snd)
  have negativeValue := difference_primrec.comp (const 0)
    (succ.comp (nat_div.comp (nat_sub.comp neg (const 1)) snd))
  have quotient := Primrec.ite zeroDivisor (const (0 : ℤ))
    (Primrec.ite (Primrec.eq.comp neg (const 0)) positiveValue negativeValue)
  refine quotient.to₂.of_eq fun z d => ?_
  cases d with
  | zero => simp
  | succ d =>
    cases z with
    | ofNat n =>
      simp only [intParts_ofNat, Nat.succ_ne_zero, ite_false, ite_true]
      rfl
    | negSucc n =>
      simp only [intParts_negSucc, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
      rw [Int.negSucc_ediv_ofNat_succ]
      simp [difference, Int.negSucc_eq]

instance (a b : ℤ) : Primcodable (QuadraticAlgebra ℤ a b) :=
  Primcodable.ofEquiv (ℤ × ℤ) (QuadraticAlgebra.equivProd a b)

private theorem pairCoords_primrec (a b : ℤ) : Primrec (QuadraticAlgebra.equivProd a b :
    QuadraticAlgebra ℤ a b ≃ ℤ × ℤ) := Primrec.of_equiv

private theorem ofCoords_primrec (a b : ℤ) :
    Primrec (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : QuadraticAlgebra ℤ a b)) :=
  Primrec.of_equiv_symm (e := QuadraticAlgebra.equivProd a b)

/-- Addition of exact integer pairs in a quadratic algebra. -/
theorem quadraticAdd_primrec (a b : ℤ) : Primrec₂
    ((· + ·) : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b) := by
  open Primrec in
  let Input := QuadraticAlgebra ℤ a b × QuadraticAlgebra ℤ a b
  have x := (pairCoords_primrec a b).comp (fst : Primrec (Prod.fst : Input → _))
  have y := (pairCoords_primrec a b).comp (snd : Primrec (Prod.snd : Input → _))
  exact ((ofCoords_primrec a b).comp ((intAdd_primrec.comp (fst.comp x) (fst.comp y)).pair
    (intAdd_primrec.comp (snd.comp x) (snd.comp y)))).to₂

/-- Multiplication of exact integer pairs with the relation `ω² = a + bω`. -/
theorem quadraticMul_primrec (a b : ℤ) : Primrec₂
    ((· * ·) : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b) := by
  open Primrec in
  let Input := QuadraticAlgebra ℤ a b × QuadraticAlgebra ℤ a b
  have x := (pairCoords_primrec a b).comp (fst : Primrec (Prod.fst : Input → _))
  have y := (pairCoords_primrec a b).comp (snd : Primrec (Prod.snd : Input → _))
  have reRe := intMul_primrec.comp (fst.comp x) (fst.comp y)
  have reIm := intMul_primrec.comp (fst.comp x) (snd.comp y)
  have imRe := intMul_primrec.comp (snd.comp x) (fst.comp y)
  have imIm := intMul_primrec.comp (snd.comp x) (snd.comp y)
  have re := intAdd_primrec.comp reRe (intMul_primrec.comp (const a) imIm)
  have im := intAdd_primrec.comp (intAdd_primrec.comp reIm imRe) (intMul_primrec.comp (const b) imIm)
  refine ((ofCoords_primrec a b).comp (re.pair im)).to₂.of_eq ?_
  rintro ⟨r, s⟩ ⟨t, u⟩
  ext <;> simp [QuadraticAlgebra.equivProd, mul_assoc]

namespace Eisenstein

theorem add_primrec : Primrec₂ ((· + ·) : Eisenstein → Eisenstein → Eisenstein) :=
  quadraticAdd_primrec (-1) (-1)

theorem mul_primrec : Primrec₂ ((· * ·) : Eisenstein → Eisenstein → Eisenstein) :=
  quadraticMul_primrec (-1) (-1)

end Eisenstein

end Undec.Recognition
