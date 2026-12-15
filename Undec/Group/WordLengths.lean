module

public import SmallPresentation.Computability

/-! Length estimates for substitution and powers of literal words. -/

@[expose] public section

namespace SmallPresentationStatements.Word

variable {m n : ℕ}

theorem length_power (w : Word n) (k : ℕ) : (power w k).length = k * w.length := by
  simp [power, List.length_flatten, List.sum_replicate]

theorem length_subst_le (c : Fin n → Word m) (k : ℕ)
    (hk : ∀ j, (c j).length ≤ k) (w : Word n) : (subst c w).length ≤ k * w.length := by
  induction w with
  | nil => simp [subst]
  | cons h w ih =>
    rcases h with ⟨i, b⟩
    have hb := hk i
    cases b <;>
      simp only [subst, List.flatMap_cons, Bool.false_eq_true, ite_false, ite_true, inverse,
        List.length_append, List.length_map, List.length_reverse, List.length_cons, Nat.mul_succ] at ih ⊢ <;>
      omega

/-- The maximum substitution length works for every input word. -/
theorem length_subst_le_max (c : Fin n → Word m) (w : Word n) :
    (subst c w).length ≤ (Finset.univ.sup fun i => (c i).length) * w.length :=
  length_subst_le c _ (fun i => Finset.le_sup (f := fun j => (c j).length) (Finset.mem_univ i)) w

end SmallPresentationStatements.Word
