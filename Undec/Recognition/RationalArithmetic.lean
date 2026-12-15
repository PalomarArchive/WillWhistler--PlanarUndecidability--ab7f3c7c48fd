module

public import Undec.Recognition.ValueArithmetic
public import Mathlib.Data.Rat.Encodable

/-! Primitive recursion for rational arithmetic with the reduced-coordinate encoding. -/

@[expose] public section

namespace Undec.Recognition

private def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

private theorem euclidStep_primrec : Primrec euclidStep := by
  open Primrec in
  exact Primrec.ite (Primrec.eq.comp fst (const 0)) .id ((nat_mod.comp snd fst).pair fst)

private theorem euclid_zero (n b : ℕ) : (euclidStep^[n]) (0, b) = (0, b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem euclid_done (n a b : ℕ) (bound : a ≤ n) :
    (euclidStep^[n]) (a, b) = (0, a.gcd b) := by
  induction n generalizing a b with
  | zero =>
    have h : a = 0 := by omega
    subst a
    simp
  | succ n ih =>
    by_cases hz : a = 0
    · subst a
      simpa only [Nat.gcd_zero_left] using euclid_zero (n + 1) b
    · have smaller := Nat.mod_lt b (Nat.pos_of_ne_zero hz)
      rw [Function.iterate_succ_apply, euclidStep, ite_eq_right hz, Nat.gcd_rec a b]
      exact ih (b % a) a (by omega)

/-- The bounded Euclidean iteration computes the greatest common divisor. -/
theorem natGcd_primrec : Primrec₂ Nat.gcd := by
  open Primrec in
  have iter : Primrec (fun p : ℕ × ℕ => (euclidStep^[p.1]) p) :=
    nat_iterate fst .id (euclidStep_primrec.comp snd).to₂
  exact (snd.comp iter).to₂.of_eq fun a b => congrArg Prod.snd (euclid_done a a b le_rfl)

private abbrev ReducedPair := {nd : ℤ × ℕ // 0 < nd.2 ∧ nd.1.natAbs.Coprime nd.2}

private theorem reduced_primrec : PrimrecPred (fun nd : ℤ × ℕ => 0 < nd.2 ∧ nd.1.natAbs.Coprime nd.2) := by
  open Primrec in
  exact (nat_lt.comp (const 0) snd).and
    (Primrec.eq.comp (natGcd_primrec.comp (intNatAbs_primrec.comp fst) snd) (const 1))

private instance : Primcodable ReducedPair := Primcodable.subtype reduced_primrec

private def rationalPairs : ℚ ≃ ReducedPair where
  toFun a := ⟨(a.num, a.den), Nat.pos_of_ne_zero a.den_nz, a.reduced⟩
  invFun nd := ⟨nd.val.1, nd.val.2, Nat.ne_of_gt nd.property.1, nd.property.2⟩
  left_inv a := by cases a; rfl
  right_inv nd := by cases nd; rfl

/-- Use the raw reduced numerator and denominator, matching Mathlib's rational encoding. -/
@[no_expose, instance_reducible] def ratPrimcodable : Primcodable ℚ :=
  Primcodable.ofEquiv ReducedPair rationalPairs

/-- The reduced-coordinate codec extends the existing rational encoding. -/
theorem ratPrimcodable_encode (a : ℚ) :
    @Encodable.encode ℚ ratPrimcodable.toEncodable a = @Encodable.encode ℚ Rat.instEncodable a := by
  unfold ratPrimcodable
  rfl

local instance : Primcodable ℚ := ratPrimcodable

private theorem rawPair_primrec : Primrec (fun a : ℚ => (a.num, a.den)) :=
  (Primrec.subtype_val (hp := reduced_primrec)).comp (Primrec.of_equiv (e := rationalPairs))

theorem ratNum_primrec : Primrec Rat.num := Primrec.fst.comp rawPair_primrec

theorem ratDen_primrec : Primrec Rat.den := Primrec.snd.comp rawPair_primrec

/-- Forming and reducing a rational fraction is primitive recursive. -/
theorem mkRat_primrec : Primrec₂ mkRat := by
  open Primrec in
  let Input := ℤ × ℕ
  have divisor : Primrec fun p : Input => p.2.gcd p.1.natAbs := natGcd_primrec.comp snd (intNatAbs_primrec.comp fst)
  let zeroDenominator : PrimrecPred (fun p : Input => p.2 = 0) := Primrec.eq.comp snd (const 0)
  have num := Primrec.ite zeroDenominator (const (0 : ℤ)) (intDivNat_primrec.comp fst divisor)
  have den := Primrec.ite zeroDenominator (const 1) (nat_div.comp snd divisor)
  have coords : Primrec (fun p : Input => (rationalPairs (mkRat p.1 p.2)).val) :=
    (num.pair den).of_eq fun p => by
      change _ = ((mkRat p.1 p.2).num, (mkRat p.1 p.2).den)
      rw [Rat.num_mkRat, Rat.den_mkRat]
  have reduced : Primrec (fun p : Input => rationalPairs (mkRat p.1 p.2)) :=
    (Primrec.subtype_val_iff (hp := reduced_primrec)).mp coords
  exact ((Primrec.of_equiv_symm (e := rationalPairs)).comp reduced).to₂.of_eq
    (fun a b => rationalPairs.symm_apply_apply _)

theorem ratAdd_primrec : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  open Primrec in
  let Input := ℚ × ℚ
  have first : Primrec (fun p : Input => p.1.num * (p.2.den : ℤ)) :=
    intMul_primrec.comp (ratNum_primrec.comp fst) (intNatCast_primrec.comp (ratDen_primrec.comp snd))
  have second : Primrec (fun p : Input => p.2.num * (p.1.den : ℤ)) :=
    intMul_primrec.comp (ratNum_primrec.comp snd) (intNatCast_primrec.comp (ratDen_primrec.comp fst))
  have den : Primrec (fun p : Input => p.1.den * p.2.den) :=
    nat_mul.comp (ratDen_primrec.comp fst) (ratDen_primrec.comp snd)
  exact (mkRat_primrec.comp (intAdd_primrec.comp first second) den).to₂.of_eq
    (fun a b => (Rat.add_def' a b).symm)

theorem ratMul_primrec : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  open Primrec in
  let Input := ℚ × ℚ
  have num : Primrec (fun p : Input => p.1.num * p.2.num) :=
    intMul_primrec.comp (ratNum_primrec.comp fst) (ratNum_primrec.comp snd)
  have den : Primrec (fun p : Input => p.1.den * p.2.den) :=
    nat_mul.comp (ratDen_primrec.comp fst) (ratDen_primrec.comp snd)
  exact (mkRat_primrec.comp num den).to₂.of_eq (fun a b => (Rat.mul_def' a b).symm)

end Undec.Recognition
