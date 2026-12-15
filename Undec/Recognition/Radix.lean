module

public import Undec.Statement.Defs

/-! The common indexing of dense tensor tables. -/

@[expose] public section

namespace Undec.Recognition

/-- Read the digits of a table index, least significant first. -/
def radixIndex (q : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldr (fun digit acc => digit + q * acc) 0

theorem radixIndex_primrec (q : ℕ) : Primrec (radixIndex q) := by
  open Primrec in
  exact list_foldr Primrec.id (const 0)
    (nat_add.comp (fst.comp snd) (nat_mul.comp (const q) (snd.comp snd))).to₂

theorem radixIndex_ofFn {q n : ℕ} (f : Fin n → Fin q) :
    radixIndex q (List.ofFn fun i => (f i).val) = (finFunctionFinEquiv f).val := by
  induction n with
  | zero => simp [radixIndex]
  | succ n ih =>
    rw [List.ofFn_succ]
    change (f 0).val + q * radixIndex q (List.ofFn fun i => (f i.succ).val) = _
    rw [ih, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end Undec.Recognition
