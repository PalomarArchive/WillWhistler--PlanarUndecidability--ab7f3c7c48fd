module

public import Undec.SingleConstraint.RankOnePeriod
public import Undec.SingleConstraint.RankOneRealFactors
public import Undec.SingleConstraint.ReducedRankOneLists

/-! A real nonzero rank-one tensor of arity at most nine closes in at most four copies. -/

@[expose] public section

namespace Undec.SingleConstraint

open RankOneClosure Signature
open scoped BigOperators Fin.CommRing

private abbrev Factor := Fin 5 → Qbar

private def ClosesWithin (F : Signature Qbar 5) (bound : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ bound ∧ Closed F k

/-- The same cyclic shortening applies to a list and to a repeated period.
The local moves specify how to restore the original constraint at each vertex. -/
private theorem closeByReduction (P : (n : ℕ) → (Fin n → Factor) → Prop)
    (emb : Qbar →ₐ[ℚ] ℂ) {small bound : ℕ} (small_pos : 1 ≤ small)
    (rotate : ∀ {n} (f : Fin n → Factor) (i : Fin n), P n (f ∘ finCycle i) → P n f)
    (delete : ∀ {n} (x : Factor) (f : Fin n → Factor), (∑ z, x z) ≠ 0 →
      P n f → P (n + 1) (Fin.cons x f))
    (merge : ∀ {n} (x y : Factor) (f : Fin n → Factor),
      P (n + 1) (Fin.cons (x * y) f) → P (n + 2) (Fin.cons x (Fin.cons y f)))
    (short : ∀ {n} (f : Fin n → Factor), n ≤ small → (∀ i, f i ≠ 0) →
      (∀ i z, (emb (f i z)).im = 0) → P n f)
    (reduced : ∀ {n} [NeZero n] (f : Fin n → Factor), small < n → n ≤ bound →
      (∀ i, f i ≠ 0) → (∀ i z, (emb (f i z)).im = 0) → (∀ i, (∑ z, f i z) = 0) →
      (∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))) → P n f)
    {n : ℕ} (f : Fin n → Factor) (size : n ≤ bound) (nonzero : ∀ i, f i ≠ 0)
    (real : ∀ i z, (emb (f i z)).im = 0) : P n f := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases short_size : n ≤ small
    · exact short f short_size nonzero real
    have two : 2 ≤ n := by omega
    obtain ⟨m, split⟩ := Nat.exists_eq_add_of_le two
    rw [Nat.add_comm] at split
    subst n
    by_cases sums : ∀ i, (∑ z, f i z) = 0
    · by_cases disjoint : ∀ i, Disjoint (rankOneSupport (f i)) (rankOneSupport (f (i + 1)))
      · exact reduced f (by omega) size nonzero real sums disjoint
      push Not at disjoint
      obtain ⟨i, meet⟩ := disjoint
      let u := f ∘ finCycle i
      have head : u 0 = f i := by simp [u, finCycle_apply]
      have next : u 1 = f (i + 1) := by simp [u, finCycle_apply, add_comm]
      obtain ⟨z, hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp meet
      obtain ⟨atFirst, atSecond⟩ := Finset.mem_inter.mp hz
      have product_nonzero : u 0 * u 1 ≠ 0 := by
        intro zero
        have h := congrFun zero z
        exact mul_ne_zero (mem_rankOneSupport.mp (head.symm ▸ atFirst))
          (mem_rankOneSupport.mp (next.symm ▸ atSecond)) h
      let tail := Fin.tail (Fin.tail u)
      let shorter : Fin (m + 1) → Factor := Fin.cons (u 0 * u 1) tail
      have shorter_nonzero (j : Fin (m + 1)) : shorter j ≠ 0 := by
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [shorter, Fin.cons_zero] using product_nonzero
        · exact nonzero (finCycle i k.succ.succ)
      have shorter_real (j : Fin (m + 1)) (z : Fin 5) : (emb (shorter j z)).im = 0 := by
        refine Fin.cases ?_ (fun k => ?_) j
        · change (emb (f (finCycle i 0) z * f (finCycle i 1) z)).im = 0
          rw [map_mul, Complex.mul_im, real, real, mul_zero, zero_mul, add_zero]
        · exact real (finCycle i k.succ.succ) z
      have restored := merge (u 0) (u 1) tail
        (ih (m + 1) (by omega) shorter (by omega) shorter_nonzero shorter_real)
      have tuple : Fin.cons (u 0) (Fin.cons (u 1) tail) = u := by
        rw [show u 1 = Fin.tail u 0 from rfl, show tail = Fin.tail (Fin.tail u) from rfl,
          Fin.cons_self_tail, Fin.cons_self_tail]
      rw [tuple] at restored
      exact rotate f i restored
    · push Not at sums
      obtain ⟨i, nonzero_sum⟩ := sums
      let u := f ∘ finCycle i
      have head : u 0 = f i := by simp [u, finCycle_apply]
      have restored := delete (u 0) (Fin.tail u) (head.symm ▸ nonzero_sum)
        (ih (m + 1) (by omega) (Fin.tail u) (by omega)
          (fun j => nonzero (finCycle i j.succ)) (fun j => real (finCycle i j.succ)))
      rw [Fin.cons_self_tail] at restored
      exact rotate f i restored

private theorem pairing_swap {x y : Factor} (h : rankOnePairing x y ≠ 0) : rankOnePairing y x ≠ 0 := by
  rwa [rankOnePairing_comm]

private theorem empty_closes (f : Fin 0 → Factor) : Closed (rankOneTensor f) 1 :=
  Closed.ofNonzeroNullary rfl ⟨Fin.elim0, by simp [rankOneTensor]⟩

private theorem short_period_closes (emb : Qbar →ₐ[ℚ] ℂ) {n : ℕ} (f : Fin n → Factor)
    (size : n ≤ 4) (nonzero : ∀ i, f i ≠ 0) (real : ∀ i z, (emb (f i z)).im = 0) :
    ClosesWithin (rankOneTensor (Fin.append f f)) 2 := by
  refine closeByReduction (fun _ g => ClosesWithin (rankOneTensor (Fin.append g g)) 2) emb
    (small := 2) (bound := 4) (by decide) ?_ ?_ ?_ ?_ ?_ f size nonzero real
  · intro n g i
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.rotateDouble g i close⟩
  · intro n x g sum
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.deleteDouble x g sum close⟩
  · intro n x y g
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.mergeDouble x y g close⟩
  · intro n g size nonzero real
    interval_cases n
    · exact ⟨1, by decide, by decide, empty_closes (Fin.append g g)⟩
    · refine ⟨2, by decide, by decide, Closed.joinAll (Fin.append g g) 0 ?_⟩
      intro i
      fin_cases i <;> exact rankOnePairing_self_ne_zero_of_real emb (g 0) (nonzero 0) (real 0)
    · refine ⟨2, by decide, by decide, Closed.joinAll (Fin.append g g) 1 ?_⟩
      intro i
      fin_cases i <;> first
        | exact rankOnePairing_self_ne_zero_of_real emb (g 0) (nonzero 0) (real 0)
        | exact rankOnePairing_self_ne_zero_of_real emb (g 1) (nonzero 1) (real 1)
  · intro n _ g lo hi nonzero real sums disjoint
    interval_cases n
    · exact (no_reducedRankOneList_fin_three nonzero sums disjoint).elim
    · have self (j : Fin 4) := rankOnePairing_self_ne_zero_of_real emb (g j) (nonzero j) (real j)
      rcases reducedRankOneList_fin_four_pairing nonzero sums disjoint with pair | pair
      · refine ⟨2, by decide, by decide, Closed.joinAll (Fin.append g g) 3 ?_⟩
        intro i
        fin_cases i <;> first | exact pair | exact pairing_swap pair | exact self 1 | exact self 3
      · refine ⟨2, by decide, by decide, Closed.joinAll (Fin.append g g) 1 ?_⟩
        intro i
        fin_cases i <;> first | exact pair | exact pairing_swap pair | exact self 0 | exact self 2

private theorem close_by_joining (emb : Qbar →ₐ[ℚ] ℂ) {t m : ℕ}
    (X : Fin t → Factor) (Y : Fin m → Factor) (size : m ≤ 4)
    (nonzero : ∀ i, Y i ≠ 0) (real : ∀ i z, (emb (Y i z)).im = 0)
    (pairs : ∀ i, rankOnePairing (X i) (X i.rev) ≠ 0) :
    ClosesWithin (rankOneTensor (Fin.append X Y)) 4 := by
  obtain ⟨k, lo, hi, close⟩ := short_period_closes emb Y size nonzero real
  exact ⟨2 * k, by omega, by omega, Closed.joinPrefix X Y pairs close⟩

private theorem real_factors_close (emb : Qbar →ₐ[ℚ] ℂ) {n : ℕ} (f : Fin n → Factor)
    (size : n ≤ 9) (nonzero : ∀ i, f i ≠ 0) (real : ∀ i z, (emb (f i z)).im = 0) :
    ClosesWithin (rankOneTensor f) 4 := by
  refine closeByReduction (fun _ g => ClosesWithin (rankOneTensor g) 4) emb
    (small := 5) (bound := 9) (by decide) ?_ ?_ ?_ ?_ ?_ f size nonzero real
  · intro n g i
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.rotate g i close⟩
  · intro n x g sum
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.delete x g sum close⟩
  · intro n x y g
    rintro ⟨k, lo, hi, close⟩
    exact ⟨k, lo, hi, Closed.merge x y g close⟩
  · intro n g size nonzero real
    cases n with
    | zero => exact ⟨1, by decide, by decide, empty_closes g⟩
    | succ m =>
      let X (j : Fin 1) := g (Fin.cast (Nat.add_comm 1 m) (Fin.castAdd m j))
      let Y (j : Fin m) := g (Fin.cast (Nat.add_comm 1 m) (Fin.natAdd 1 j))
      have split : Fin.append X Y = g ∘ Fin.cast (Nat.add_comm 1 m) :=
        Fin.append_castAdd_natAdd (f := g ∘ Fin.cast (Nat.add_comm 1 m))
      have closed := close_by_joining emb X Y (by omega)
        (fun _ => nonzero _) (fun _ => real _) (fun j => ?_)
      · rw [split] at closed
        simpa only [rankOneTensor_cast_factors] using closed
      · rw [Subsingleton.elim j.rev j]
        exact rankOnePairing_self_ne_zero_of_real emb (X j) (nonzero _) (real _)
  · intro n _ g lo hi nonzero real sums disjoint
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    obtain ⟨i, pairOne, pairTwo⟩ := reducedRankOneList_fin_has_cross_pairings
      (by omega) hi nonzero sums disjoint emb real
    let rotation := i - 2
    let u := g ∘ finCycle rotation
    let X (j : Fin 5) := u (Fin.castAdd m j)
    let Y (j : Fin m) := u (Fin.natAdd 5 j)
    have split : Fin.append X Y = u := Fin.append_castAdd_natAdd
    have position (j : Fin 5) : X j = g ((j.val : Fin (5 + m)) + (i - 2)) := by
      change g (Fin.castAdd m j + (i - 2)) = _
      have cast : Fin.castAdd m j = (j.val : Fin (5 + m)) := by
        apply Fin.ext
        rw [Fin.val_castAdd, Fin.val_natCast, Nat.mod_eq_of_lt (j.isLt.trans_le (Nat.le_add_right 5 m))]
      rw [cast]
    have h0 : X 0 = g (i - 2) := by simpa using position 0
    have h1 : X 1 = g (i - 1) := by
      rw [show X 1 = g (1 + (i - 2)) from position 1]
      congr 1
      rw [← one_add_one_eq_two]
      abel
    have h2 : X 2 = g i := by
      rw [show X 2 = g (2 + (i - 2)) from position 2]
      congr 1
      abel
    have h3 : X 3 = g (i + 1) := by
      rw [show X 3 = g (3 + (i - 2)) from position 3]
      congr 1
      rw [show (3 : Fin (5 + m)) = 2 + 1 by norm_num]
      abel
    have h4 : X 4 = g (i + 2) := by
      rw [show X 4 = g (4 + (i - 2)) from position 4]
      congr 1
      rw [show (4 : Fin (5 + m)) = 2 + 2 by norm_num]
      abel
    have pairs (j : Fin 5) : rankOnePairing (X j) (X j.rev) ≠ 0 := by
      fin_cases j
      · change rankOnePairing (X 0) (X 4) ≠ 0
        simpa only [h0, h4] using pairTwo
      · change rankOnePairing (X 1) (X 3) ≠ 0
        simpa only [h1, h3] using pairOne
      · change rankOnePairing (X 2) (X 2) ≠ 0
        simpa only [h2] using rankOnePairing_self_ne_zero_of_real emb (g i) (nonzero i) (real i)
      · change rankOnePairing (X 3) (X 1) ≠ 0
        simpa only [h1, h3] using pairing_swap pairOne
      · change rankOnePairing (X 4) (X 0) ≠ 0
        simpa only [h0, h4] using pairing_swap pairTwo
    obtain ⟨k, lo, hi, close⟩ := close_by_joining emb X Y (by omega)
      (fun _ => nonzero _) (fun _ => real _) pairs
    rw [split] at close
    exact ⟨k, lo, hi, Closed.rotate g rotation close⟩

/-- Lemma 9.22. A nonzero real rank-one tensor on five values of arity at most
nine has a closed planar network of nonzero value with one to four copies. -/
theorem hasNetwork_of_real_rankOne_arity_le_nine (F : Signature Qbar 5)
    (arity : F.arity ≤ 9)
    (rankOne : ∃ (c : Qbar) (f : Fin F.arity → Fin 5 → Qbar), ∀ x, F.table x = c * ∏ i, f i (x i))
    (nonzero : F.table ≠ 0) (emb : Qbar →ₐ[ℚ] ℂ) (real : ∀ x, (emb (F.table x)).im = 0) :
    HasNetwork F 4 := by
  obtain ⟨c, f, hc, factors, table⟩ := exists_real_factors emb F rankOne nonzero real
  obtain ⟨k, lo, hi, close⟩ := real_factors_close emb f arity
    (fun i => (factors i).1) (fun i => (factors i).2)
  obtain ⟨network, valid, positive, count, value⟩ := (close.of_scaled_rankOne c hc table).hasNetwork lo
  exact ⟨network, valid, positive, count.trans hi, value⟩

end Undec.SingleConstraint
