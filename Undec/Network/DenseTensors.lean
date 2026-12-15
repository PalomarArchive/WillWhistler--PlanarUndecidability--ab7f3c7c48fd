module

public import Undec.Statement.Defs
public import TauCeti.Computability.Primrec.Bitwise

/-! Dense tensor codes and their little-endian state indices. -/

@[expose] public section

namespace Undec

/-- List the entry codes in the radix order used by `Setting.tensor`. -/
def denseTensorCode (q : ℕ) (arity : ℕ+) (entry : ℕ → ℕ) : TensorCode :=
  (arity, (List.range (q ^ arity.val)).map entry)

/-- The positive arity with the specified predecessor. -/
def successorArity (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩

theorem successorArity_primrec : Primrec successorArity :=
  (Primrec.ofNat ℕ+).of_eq fun _ => rfl

theorem denseTensorCode_primrec {α : Type*} [Primcodable α] (q : ℕ)
    {arity : α → ℕ+} {entry : α → ℕ → ℕ} (ha : Primrec arity) (he : Primrec₂ entry) :
    Primrec fun x => denseTensorCode q (arity x) (entry x) := by
  have val : Primrec (PNat.val : ℕ+ → ℕ) :=
    (Primrec.succ.comp Primrec.encode).of_eq fun x => Nat.succ_pred_eq_of_pos x.pos
  exact ha.pair (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_pow.comp (Primrec.const q) (val.comp ha))) he)

theorem Setting.tensor_denseTensorCode_table (s : Setting) (arity : ℕ+) (entry : ℕ → ℕ)
    (x : Fin arity.val → Fin s.domain) :
    (s.tensor (denseTensorCode s.domain arity entry)).table x =
      s.entries.getD (entry (finFunctionFinEquiv x).val) 0 := by
  have h := (finFunctionFinEquiv x).isLt
  have ht : (finFunctionFinEquiv x).val < ((List.range (s.domain ^ arity.val)).map entry).length := by
    simpa using h
  change s.entries.getD (((List.range (s.domain ^ arity.val)).map entry).getD
    (finFunctionFinEquiv x).val 0) 0 = _
  rw [List.getD_eq_getElem _ _ ht, List.getElem_map, List.getElem_range]

/-- One digit of a raw tensor index. -/
def radixDigit (q : ℕ) [NeZero q] (index port : ℕ) : Fin q :=
  ⟨index / q ^ port % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩

theorem radixDigit_primrec (q : ℕ) [NeZero q] : Primrec₂ (radixDigit q) := by
  apply Primrec.fin_val_iff.mp
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (Primrec.nat_pow.comp (Primrec.const q) Primrec.snd)) (Primrec.const q)

@[simp] theorem radixDigit_finFunctionFinEquiv {q k : ℕ} [NeZero q]
    (x : Fin k → Fin q) (i : Fin k) :
    radixDigit q (finFunctionFinEquiv x).val i.val = x i :=
  congrFun (finFunctionFinEquiv.symm_apply_apply x) i

/-- Putting one state tuple after another shifts its radix index by the length of the first. -/
theorem radixIndex_add {q k r : ℕ} (state : Fin (k + r) → Fin q) :
    (finFunctionFinEquiv state).val =
      (finFunctionFinEquiv (state ∘ Fin.castAdd r)).val +
        q ^ k * (finFunctionFinEquiv (state ∘ Fin.natAdd k)).val := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_add, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  simp only [Function.comp_apply, Fin.val_castAdd, Fin.val_natAdd, pow_add, Finset.mul_sum, mul_left_comm]

end Undec
