module

public import Undec.Recognition.ChargeEquations
public import Undec.Recognition.CoordinateArithmetic
public import Undec.Recognition.ValueArithmetic

/-! The semidecision algorithm of Lemma 9.15(3), on densely coded tables. -/

@[expose] public section

namespace Undec.Recognition.ChargeEquations

open PolynomialCertificates Primrec

private theorem tuples_primrec (q : ℕ) : Primrec (tuples q) := by
  have step : Primrec fun ws : List (List (Fin q)) => (List.finRange q).flatMap fun x => ws.map (x :: ·) :=
    list_flatMap (const (List.finRange q)) (list_map fst (list_cons.comp (snd.comp fst) snd).to₂).to₂
  refine (nat_rec₁ [[]] (step.comp snd).to₂).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun ws : List (List (Fin q)) => (List.finRange q).flatMap fun x => ws.map (x :: ·)) ih

private theorem tableIndex_primrec (q : ℕ) : Primrec (@tableIndex q) :=
  (radixIndex_primrec q).comp (list_map .id (fin_val.comp snd).to₂)

private theorem zipWith_primrec {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (fallback : C) {f : A → B → C} (hf : Primrec₂ f) : Primrec₂ (List.zipWith f) := by
  let T := List A × List B
  let P := T × ℕ
  have size : Primrec (fun p : T => min p.1.length p.2.length) :=
    nat_min.comp (list_length.comp fst) (list_length.comp snd)
  have as : Primrec (fun p : P => p.1.1[p.2]?) := list_getElem?.comp (fst.comp fst) snd
  have bs : Primrec (fun p : P => p.1.2[p.2]?) := list_getElem?.comp (snd.comp fst) snd
  have pair : Primrec (fun p : P => (p.1.1[p.2]?.bind fun a => p.1.2[p.2]?.map (f a)).getD fallback) :=
    option_getD.comp (option_bind as (option_map (bs.comp fst) (hf.comp (snd.comp fst) snd).to₂).to₂) (const fallback)
  refine (list_map (list_range.comp size) pair.to₂).to₂.of_eq fun xs ys => ?_
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have lengths : i < xs.length ∧ i < ys.length := by
      simpa only [List.length_zipWith, lt_min_iff] using hi
    simp [getElem?_pos, lengths.1, lengths.2]

private theorem indexedSlots_primrec (q : ℕ) :
    Primrec fun a : Bool × List (Fin q) × List (Fin q) => List.zipWith (slot a.1) a.2.1 a.2.2 := by
  have encodeSlot (dual : Bool) : Primrec₂ (slot dual : Fin q → Fin q → ℕ) :=
    (Primrec.encode.comp ((const dual).pair .id)).to₂
  refine (Primrec.ite (Primrec.eq.comp fst (const true))
    ((zipWith_primrec 0 (encodeSlot true)).comp (fst.comp snd) (snd.comp snd))
    ((zipWith_primrec 0 (encodeSlot false)).comp (fst.comp snd) (snd.comp snd))).of_eq ?_
  rintro ⟨flag, a, b⟩
  cases flag <;> rfl

private theorem pos_int_primrec : PrimrecPred (fun z : ℤ => 0 < z) := by
  refine ((Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0)).and
    (nat_lt.comp (const 0) Primrec.encode)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change 2 * n % 2 = 0 ∧ 0 < 2 * n ↔ 0 < (n : ℤ)
    omega
  | negSucc n =>
    have encoded : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
      change Equiv.intEquivNat (Int.negSucc n) = _
      simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]
    rw [encoded]
    omega

private theorem admissible_primrec (q : ℕ) :
    PrimrecPred fun a : List ℤ × Bool × List (Fin q) => admissible a.1 a.2.1 a.2.2 := by
  let T := List ℤ × Bool × List (Fin q)
  have value : Primrec (fun a : T => (a.2.2.map fun i => a.1.getD i.val 0).sum) :=
    (list_sum_primrec intAdd_primrec).comp
      (list_map (snd.comp snd) ((list_getD 0).comp (fst.comp fst) (fin_val.comp snd)).to₂)
  have chosen : PrimrecPred (fun a : T => a.2.1 = true) := Primrec.eq.comp (fst.comp snd) (const true)
  refine ((chosen.and (pos_int_primrec.comp value)).or
    (chosen.not.and (Primrec.eq.comp value (const 0)))).of_eq ?_
  rintro ⟨z, b, a⟩
  cases b <;> simp [admissible]

variable {R : Type} [Ring R] [Primcodable R]

private theorem tableEquation_primrec (q : ℕ) :
    Primrec (fun a : Bool × Table R × List (Fin q) => tableEquation a.1 a.2.1 a.2.2) := by
  let T := Bool × Table R × List (Fin q)
  let P := T × List (Fin q)
  have configs : Primrec (fun a : T => tuples q a.2.1.1) := (tuples_primrec q).comp (fst.comp (fst.comp snd))
  have data : Primrec (fun a : P => a.1.2.1.2) := snd.comp (fst.comp (snd.comp fst))
  have entry : Primrec (fun a : P => a.1.2.1.2.getD (tableIndex a.2) 0) :=
    (list_getD 0).comp data ((tableIndex_primrec q).comp snd)
  have indices : Primrec (fun a : P => List.zipWith (slot a.1.1) a.1.2.2 a.2) :=
    (indexedSlots_primrec q).comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))
  exact list_map configs (entry.pair indices).to₂

private theorem equalityEquation_primrec (q : ℕ) : Primrec (equalityEquation R : List (Fin q) → Equation R) := by
  let T := List (Fin q) × Fin q
  have index : Primrec₂ (fun (a : T) i => slot false i a.2) :=
    (Primrec.encode.comp ((const false).pair (snd.pair (snd.comp fst)))).to₂
  exact list_map (const (List.finRange q)) ((const 1).pair (list_map fst index)).to₂

private theorem tableEquations_primrec (q : ℕ) :
    Primrec (fun a : List ℤ × Bool × Bool × Table R => tableEquations q a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let T := List ℤ × Bool × Bool × Table R
  let P := T × List (Fin q)
  have configs : Primrec (fun a : T => tuples q a.2.2.2.1) :=
    (tuples_primrec q).comp (fst.comp (snd.comp (snd.comp snd)))
  have admiss : PrimrecPred (fun a : P => admissible a.1.1 a.1.2.2.1 a.2) :=
    (admissible_primrec q).comp ((fst.comp fst).pair ((fst.comp (snd.comp (snd.comp fst))).pair snd))
  have table : Primrec (fun a : P => tableEquation a.1.2.1 a.1.2.2.2 a.2) :=
    (tableEquation_primrec q).comp ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp (snd.comp fst))).pair snd))
  exact listFilterMap configs (Primrec.ite admiss (const none) (option_some.comp table)).to₂

private theorem equalityEquations_primrec (q : ℕ) :
    Primrec₂ (fun (charges : List ℤ) (k : ℕ) => equalityEquations R q k charges) := by
  let T := List ℤ × ℕ
  let P := T × List (Fin q)
  have admiss : PrimrecPred (fun a : P => admissible a.1.1 false a.2) :=
    (admissible_primrec q).comp ((fst.comp fst).pair ((const false).pair snd))
  exact (listFilterMap ((tuples_primrec q).comp snd)
    (Primrec.ite admiss (const none) (option_some.comp ((equalityEquation_primrec q).comp snd))).to₂).to₂

/-- The compiler runs bounded loops over the tensor tables and finite tuples. -/
theorem compile_primrec (q : ℕ) : Primrec₂ (compile (R := R) q) := by
  let T := Tables R × List ℤ
  have constraint : Primrec (fun a : T => a.1.1.flatMap fun t => tableEquations q a.2 true t.1 t.2) :=
    list_flatMap (fst.comp fst) ((tableEquations_primrec q).comp ((snd.comp fst).pair
      ((const true).pair ((fst.comp snd).pair (snd.comp snd))))).to₂
  have structural : Primrec (fun a : T => a.1.2.1.flatMap fun t => tableEquations q a.2 false false t) :=
    list_flatMap (fst.comp (snd.comp fst)) ((tableEquations_primrec q).comp ((snd.comp fst).pair
      ((const false).pair ((const false).pair snd)))).to₂
  have equalities : Primrec (fun a : T => if a.1.2.2 then [1, 2, 3].flatMap fun k => equalityEquations R q k a.2 else []) :=
    Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (const true))
      (list_flatMap (const [1, 2, 3]) ((equalityEquations_primrec q).comp (snd.comp fst) snd).to₂) (const [])
  exact (list_append.comp (list_append.comp (list_append.comp (const _) constraint) structural) equalities).to₂

/-- Given exact table entries in an effective coefficient field, the search
halts exactly when the selected tensors have a system of charges. -/
theorem hasCharges_re {K : Type} [Field K] [CharZero K] [Primcodable K] [Algebra K Qbar]
    [Algebra.IsAlgebraic K Qbar] (q : ℕ) (add : Primrec₂ ((· + ·) : K → K → K))
    (mul : Primrec₂ ((· * ·) : K → K → K)) :
    REPred fun input : Tables K => (input.palette.map (algebraMap K Qbar) : Palette Qbar q).HasCharges input.selected := by
  have verifies : REPred fun a : Tables K × List ℤ => Solvable (algebraMap K Qbar) (compile q a.1 a.2) :=
    (solvable_re (E := Qbar) add mul).comp (compile_primrec (R := K) q).to_comp
  exact verifies.exists.of_eq fun input => (hasCharges_iff_exists_solvable (algebraMap K Qbar) q input).symm

omit [Ring R] [Primcodable R] in
/-- The search works with the embedding of any exact presentation. -/
theorem hasCharges_re_of_presentation {q : ℕ} (P : Presentation q) [Primcodable P.K]
    (add : Primrec₂ ((· + ·) : P.K → P.K → P.K)) (mul : Primrec₂ ((· * ·) : P.K → P.K → P.K)) :
    REPred fun input : Tables P.K => (input.palette.map P.intoQbar : Palette Qbar q).HasCharges input.selected := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  let : Algebra P.K Qbar := P.intoQbar.toAlgebra
  let : IsScalarTower ℚ P.K Qbar := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.IsAlgebraic P.K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) P.K
  exact hasCharges_re q add mul

/-- Lemma 9.15(3). For a presented coefficient field, the algorithm takes
the signature tables and designated labels in exact rational coordinates. -/
theorem _root_.Undec.Presentation.hasCharges_re {q : ℕ} (P : Presentation q) :
    letI := P.coordinatePrimcodable
    REPred fun input : Tables P.K => (input.palette.map P.intoQbar : Palette Qbar q).HasCharges input.selected := by
  let _ := P.coordinatePrimcodable
  exact hasCharges_re_of_presentation P P.fieldAdd_primrec P.fieldMul_primrec

end Undec.Recognition.ChargeEquations
