module

public import Undec.Core.Holant.Complexity.Structured.NaturalDivisionSemantics
public import Mathlib.Tactic

/-!
# A bit-length bound for Euclidean gcd steps

After the first nonterminal step, Euclidean states are ordered: the second
entry is smaller than the first. Two further nonterminal steps reduce the
sum of the entries by at least a factor of two. This supplies a bound in
the input's binary length for a later framed-list iteration machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- One total Euclidean step, stationary once the remainder reaches zero. -/
def gcdStep (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.2 = 0 then state
  else (state.2, state.1 % state.2)

@[simp] theorem gcdStep_zero (value : ℕ) :
    gcdStep (value, 0) = (value, 0) := by
  simp [gcdStep]

theorem gcdStep_nonzero
    (first second : ℕ) (hsecond : second ≠ 0) :
    gcdStep (first, second) =
      (second, first % second) := by
  simp [gcdStep, hsecond]

/-- The Euclidean update preserves the common divisor. -/
theorem gcdStep_gcd (state : ℕ × ℕ) :
    Nat.gcd (gcdStep state).1
      (gcdStep state).2 =
        Nat.gcd state.1 state.2 := by
  rcases state with ⟨first, second⟩
  by_cases h : second = 0
  · subst second
    simp
  · rw [gcdStep_nonzero first second h]
    calc
      Nat.gcd second (first % second) =
          Nat.gcd (first % second) second :=
        Nat.gcd_comm _ _
      _ = Nat.gcd second first :=
        (Nat.gcd_rec second first).symm
      _ = Nat.gcd first second :=
        Nat.gcd_comm _ _

/-- For `0 < remainder < divisor`, a Euclidean step on the pair
`(divisor, remainder)` has total size at most the old divisor. -/
theorem remainder_add_mod_le
    (divisor remainder : ℕ)
    (hpositive : 0 < remainder)
    (hsmaller : remainder < divisor) :
    remainder + divisor % remainder ≤
      divisor := by
  by_cases hhalf : 2 * remainder ≤ divisor
  · have hmod := Nat.mod_lt divisor hpositive
    omega
  · have hlt : divisor < (1 + 1) * remainder := by
      omega
    have hquotient : divisor / remainder = 1 :=
      Nat.div_eq_of_lt_le (by omega) hlt
    have hdivision := Nat.mod_add_div divisor remainder
    rw [hquotient] at hdivision
    omega

/-- One Euclidean step orders a nonterminal state. -/
theorem gcdStep_ordered
    (first second : ℕ)
    (hsecond : 0 < second) :
    (gcdStep (first, second)).2 <
      (gcdStep (first, second)).1 := by
  rw [gcdStep_nonzero first second
    (Nat.ne_of_gt hsecond)]
  exact Nat.mod_lt first hsecond

/-- Two steps from an ordered nonterminal pair either terminate or leave a
new ordered pair whose sum is at most the old second entry. -/
theorem gcdStep_two_size
    (first second : ℕ)
    (hsecond : 0 < second) :
    let next := gcdStep (gcdStep (first, second))
    next.2 = 0 ∨
      (next.2 < next.1 ∧
        next.1 + next.2 ≤ second) := by
  let remainder := first % second
  have hremainder : remainder < second := by
    exact Nat.mod_lt first hsecond
  by_cases hzero : remainder = 0
  · simp [gcdStep_nonzero first second
      (Nat.ne_of_gt hsecond), remainder, hzero]
  · have hpositive : 0 < remainder :=
      Nat.pos_of_ne_zero hzero
    have hsum :=
      remainder_add_mod_le second remainder
        hpositive hremainder
    simp only [gcdStep_nonzero first second
      (Nat.ne_of_gt hsecond)]
    rw [gcdStep_nonzero second remainder hzero]
    exact Or.inr
      ⟨Nat.mod_lt second hpositive, hsum⟩

/-- Halving a positive natural strictly decreases its binary length. -/
theorem natSize_div_two_lt
    (value : ℕ) (hpositive : 0 < value) :
    Nat.size (value / 2) < Nat.size value := by
  have hsize : 0 < Nat.size value :=
    Nat.size_pos.mpr hpositive
  obtain ⟨exponent, heq⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt hsize)
  have hvalue : value < 2 ^ Nat.size value :=
    Nat.lt_size_self value
  rw [heq, pow_succ] at hvalue
  have hhalf : value / 2 < 2 ^ exponent := by
    omega
  have hle : Nat.size (value / 2) ≤ exponent :=
    Nat.size_le.mpr hhalf
  omega

private theorem gcdStep_iterate_zero
    (steps value : ℕ) :
    (gcdStep^[steps]) (value, 0) =
      (value, 0) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply,
        gcdStep_zero, ih]

private theorem gcdStep_iterate_succ_two
    (steps : ℕ) (state : ℕ × ℕ) :
    (gcdStep^[2 * (steps + 1)]) state =
      (gcdStep^[2 * steps])
        (gcdStep (gcdStep state)) := by
  rw [show 2 * (steps + 1) =
      2 * steps + 2 by omega,
    Function.iterate_add_apply]
  rfl

/-- An ordered pair reaches a zero remainder after twice the binary size
of its sum. -/
private theorem gcdStep_ordered_terminates
    (bound : ℕ) :
    ∀ first second : ℕ,
      second < first →
      Nat.size (first + second) ≤ bound →
      ((gcdStep^[2 * bound])
        (first, second)).2 = 0 := by
  induction bound with
  | zero =>
      intro first second hordered hsize
      have hpositive : 0 < first + second := by omega
      have hsizePositive :
          0 < Nat.size (first + second) :=
        Nat.size_pos.mpr hpositive
      omega
  | succ bound ih =>
      intro first second hordered hsize
      by_cases hzero : second = 0
      · subst second
        rw [gcdStep_iterate_zero]
      · have hpositive : 0 < second :=
          Nat.pos_of_ne_zero hzero
        let next :=
          gcdStep (gcdStep (first, second))
        have hstep :=
          gcdStep_two_size first second hpositive
        have hafter :
            (gcdStep^[2 * (bound + 1)])
                (first, second) =
              (gcdStep^[2 * bound]) next := by
          exact gcdStep_iterate_succ_two bound
            (first, second)
        rcases hstep with hfinished | ⟨horderedNext, hsum⟩
        · have hfixed :
              (gcdStep^[2 * bound]) next =
                next := by
            have heq : next = (next.1, 0) :=
              Prod.ext rfl hfinished
            rw [heq]
            exact gcdStep_iterate_zero _ _
          rw [hafter, hfixed]
          exact hfinished
        · have hhalf :
              next.1 + next.2 ≤
                (first + second) / 2 := by
            have hsum' :
                next.1 + next.2 ≤ second := by
              simpa [next] using hsum
            omega
          have hsizeNext :
              Nat.size (next.1 + next.2) ≤
                bound := by
            have hpositiveSum :
                0 < first + second := by omega
            have hsizeMono :=
              Nat.size_le_size hhalf
            have hsizeStrict :=
              natSize_div_two_lt
                (first + second) hpositiveSum
            omega
          rw [hafter]
          exact ih next.1 next.2
            (by simpa [next] using horderedNext)
            hsizeNext

private theorem gcdStep_iterate_gcd
    (steps : ℕ) (state : ℕ × ℕ) :
    Nat.gcd ((gcdStep^[steps]) state).1
      ((gcdStep^[steps]) state).2 =
        Nat.gcd state.1 state.2 := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (gcdStep state)).trans
        (gcdStep_gcd state)

/-- Every input pair reaches its exact gcd after a number of Euclidean
steps linear in the binary size of the sum. -/
theorem gcdStep_bounded_correct
    (first second : ℕ) :
    (gcdStep^[2 * Nat.size (first + second) + 1])
        (first, second) =
      (Nat.gcd first second, 0) := by
  let steps := 2 * Nat.size (first + second) + 1
  let result := (gcdStep^[steps]) (first, second)
  have hfinished : result.2 = 0 := by
    by_cases hzero : second = 0
    · subst second
      simp [result, steps, gcdStep_iterate_zero]
    · have hpositive : 0 < second :=
        Nat.pos_of_ne_zero hzero
      let next := gcdStep (first, second)
      have hordered : next.2 < next.1 := by
        simpa [next] using
          gcdStep_ordered first second hpositive
      have hsum :
          next.1 + next.2 ≤
            first + second := by
        simp [next, gcdStep_nonzero first second hzero]
        have hmod := Nat.mod_le first second
        omega
      have hsize :
          Nat.size (next.1 + next.2) ≤
            Nat.size (first + second) :=
        Nat.size_le_size hsum
      have h :=
        gcdStep_ordered_terminates
          (Nat.size (first + second))
          next.1 next.2 hordered hsize
      change ((gcdStep^[steps])
        (first, second)).2 = 0
      rw [show steps =
          (2 * Nat.size (first + second)).succ by
        dsimp [steps],
        Function.iterate_succ_apply]
      exact h
  have hpreserved :=
    gcdStep_iterate_gcd steps (first, second)
  have hfirst : result.1 =
      Nat.gcd first second := by
    simpa [result, hfinished] using
      hpreserved
  exact Prod.ext hfirst hfinished

end Undec.Core.Holant.Complexity.Structured
