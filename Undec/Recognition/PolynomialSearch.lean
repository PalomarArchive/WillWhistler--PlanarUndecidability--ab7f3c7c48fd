module

public import Undec.Recognition.PolynomialCertificates
public import TauCeti.Computability.RE

/-! The computable verifier and unbounded search for polynomial certificates. -/

@[expose] public section

namespace Undec.Recognition.PolynomialCertificates

open Primrec

section Arithmetic

variable {R : Type} [CommSemiring R] [Primcodable R]

theorem list_sum_primrec {K : Type} [AddMonoid K] [Primcodable K] (add : Primrec₂ ((· + ·) : K → K → K)) :
    Primrec (List.sum : List K → K) :=
  (list_foldr .id (const 0) ((add.comp fst snd).comp snd).to₂).of_eq fun _ => List.sum_eq_foldr.symm

theorem list_prod_primrec (mul : Primrec₂ ((· * ·) : R → R → R)) :
    Primrec (List.prod : List R → R) :=
  (list_foldr .id (const 1) ((mul.comp fst snd).comp snd).to₂).of_eq fun _ => List.prod_eq_foldr.symm

theorem pow_primrec (mul : Primrec₂ ((· * ·) : R → R → R)) : Primrec₂ ((· ^ ·) : R → ℕ → R) := by
  refine (nat_rec (const 1) (mul.comp (snd.comp snd) fst).to₂).of_eq fun x n => ?_
  induction n with
  | zero => exact (pow_zero x).symm
  | succ _ ih => rw [pow_succ]; exact congrArg (· * x) ih

theorem natCast_primrec (add : Primrec₂ ((· + ·) : R → R → R)) : Primrec (Nat.cast : ℕ → R) := by
  refine (nat_rec' .id (const 0) (add.comp (snd.comp snd) (const 1)).to₂).of_eq fun n => ?_
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ _ ih => rw [Nat.cast_succ]; exact congrArg (· + 1) ih

private theorem horner_primrec (add : Primrec₂ ((· + ·) : R → R → R))
    (mul : Primrec₂ ((· * ·) : R → R → R)) : Primrec₂ (horner : R → List R → R) :=
  (list_foldr snd (const 0) (add.comp (fst.comp snd) (mul.comp (fst.comp fst) (snd.comp snd))).to₂).to₂

private theorem value_primrec {α : Type} [Primcodable α] (add : Primrec₂ ((· + ·) : R → R → R))
    (mul : Primrec₂ ((· * ·) : R → R → R)) {v : α → ℕ → R} (hv : Primrec₂ v) :
    Primrec₂ fun a eq => value (RingHom.id R) (v a) eq := by
  let I := α × Equation R
  let J := I × (R × List ℕ)
  have symbols : Primrec (fun a : J => a.2.2) := snd.comp snd
  have lookup : Primrec₂ (fun (a : J) i => v a.1.1 i) :=
    (hv.comp (fst.comp (fst.comp fst)) snd).to₂
  have term : Primrec (fun a : J => a.2.1 * (a.2.2.map (v a.1.1)).prod) :=
    mul.comp (fst.comp snd) ((list_prod_primrec mul).comp (list_map symbols lookup))
  exact ((list_sum_primrec add).comp (list_map (snd : Primrec (Prod.snd : I → Equation R)) term.to₂)).to₂

omit [CommSemiring R] in
private theorem degreeBound_primrec :
    Primrec (fun a : Certificate R × Equation R × ℕ => degreeBound a.1 a.2.1 a.2.2) := by
  let I := Certificate R × Equation R × ℕ
  let J := I × (R × List ℕ)
  have first : Primrec (fun a : I => a.1.1.length) := list_length.comp (fst.comp fst)
  have quotient : Primrec (fun a : I => (a.1.2.2.getD a.2.2 []).length) :=
    list_length.comp ((list_getD []).comp (snd.comp (snd.comp fst)) (snd.comp snd))
  have values : Primrec (fun a : J => a.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have size : Primrec₂ (fun (a : J) i => (a.1.1.2.1.getD i []).length) :=
    (list_length.comp ((list_getD []).comp (values.comp fst) snd)).to₂
  have term : Primrec₂ (fun (a : I) (t : R × List ℕ) =>
      (t.2.map fun i => (a.1.2.1.getD i []).length).sum) :=
    ((list_sum_primrec nat_add).comp (list_map (snd.comp snd) size)).to₂
  exact nat_add.comp (nat_add.comp first quotient)
    ((list_sum_primrec nat_add).comp (list_map (fst.comp snd) term))

private theorem checkAt_primrec (add : Primrec₂ ((· + ·) : R → R → R))
    (mul : Primrec₂ ((· * ·) : R → R → R)) :
    PrimrecPred (fun a : Certificate R × Equation R × ℕ × R => checkAt a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let I := Certificate R × R
  let J := Certificate R × Equation R × ℕ × R
  have read : Primrec₂ (fun (a : I) i => horner a.2 (a.1.2.1.getD i [])) :=
    ((horner_primrec add mul).comp (snd.comp fst)
      ((list_getD []).comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂
  have point : Primrec (fun a : J => a.2.2.2) := snd.comp (snd.comp snd)
  have modCoeffs : Primrec (fun a : J => a.1.1) := fst.comp fst
  have quotCoeffs : Primrec (fun a : J => a.1.2.2.getD a.2.2.1 []) :=
    (list_getD []).comp (snd.comp (snd.comp fst)) (fst.comp (snd.comp snd))
  have evaluated := (value_primrec add mul read).comp (fst.pair point) (fst.comp snd)
  have modValue := add.comp ((pow_primrec mul).comp point (list_length.comp modCoeffs))
    ((horner_primrec add mul).comp point modCoeffs)
  exact Primrec.eq.comp evaluated (mul.comp modValue ((horner_primrec add mul).comp point quotCoeffs))

/-- The certificate verifier uses only coded coefficient arithmetic and bounded loops. -/
theorem verifies_primrec (add : Primrec₂ ((· + ·) : R → R → R))
    (mul : Primrec₂ ((· * ·) : R → R → R)) :
    PrimrecPred fun a : System R × Certificate R => Verifies a.1 a.2 := by
  let I := System R × Certificate R
  let J := ℕ × I
  have eqn : Primrec (fun a : J => a.2.1.getD a.1 []) := (list_getD []).comp (fst.comp snd) fst
  have cert : Primrec (fun a : J => a.2.2) := snd.comp snd
  have bound := succ.comp (degreeBound_primrec.comp (cert.pair (eqn.pair fst)))
  have test : PrimrecRel fun (x : ℕ) (b : J) => checkAt b.2.2 (b.2.1.getD b.1 []) b.1 (x : R) :=
    (checkAt_primrec add mul).comp ((cert.comp snd).pair
      ((eqn.comp snd).pair ((fst.comp snd).pair ((natCast_primrec add).comp fst))))
  have points : PrimrecRel fun j (a : I) => ∀ x < degreeBound a.2 (a.1.getD j []) j + 1,
      checkAt a.2 (a.1.getD j []) j (x : R) :=
    (test.forall_mem_list.comp (list_range.comp bound) .id).of_eq fun _ => by simp
  have equations : PrimrecPred fun a : I => ∀ j < a.1.length, ∀ x < degreeBound a.2 (a.1.getD j []) j + 1,
      checkAt a.2 (a.1.getD j []) j (x : R) :=
    (points.forall_mem_list.comp (list_range.comp (list_length.comp fst)) .id).of_eq fun _ => by simp
  exact (nat_lt.comp (const 0) (list_length.comp (fst.comp snd))).and equations

end Arithmetic

/-- Finite polynomial systems can be semidecided over an algebraic closure. -/
theorem solvable_re {R E : Type} [Field R] [CharZero R] [Primcodable R] [Field E] [Algebra R E]
    [IsAlgClosed E] [Algebra.IsAlgebraic R E] (add : Primrec₂ ((· + ·) : R → R → R))
    (mul : Primrec₂ ((· * ·) : R → R → R)) : REPred (Solvable (algebraMap R E)) :=
  ((verifies_primrec add mul).computablePred.to_re.exists).of_eq fun _ =>
    ⟨fun ⟨_, h⟩ => solvable_of_verifies _ h, verifies_of_solvable⟩

end Undec.Recognition.PolynomialCertificates
