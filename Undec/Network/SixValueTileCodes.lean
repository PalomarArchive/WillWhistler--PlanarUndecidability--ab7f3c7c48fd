module

public import Undec.Network.SixValueLettering
public import Undec.Network.DenseTensors
public import Undec.Network.CapAttachment

/-! The dense integer tile and switch codes for the three blocks of two values. -/

@[expose] public section

namespace Undec.SixValues

open scoped BigOperators

/-- Planar CSP on six values with the integer entries used by the switch. -/
noncomputable abbrev setting : Setting := ⟨.csp, 6, [0, 1, -1, 2, -2]⟩

/-- The signs of products of character values, including zero. -/
abbrev Sign := Option Bool

def signValue (K : Type) [Ring K] : Sign → K
  | none => 0
  | some a => if a then -1 else 1

def signMul : Sign → Sign → Sign
  | some a, some b => some (a ^^ b)
  | _, _ => none

private theorem signValue_mul (K : Type) [Ring K] (a b : Sign) :
    signValue K (signMul a b) = signValue K a * signValue K b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [signMul, signValue]
  cases a <;> cases b <;> simp

def letterSign (i : Fin 3) (x : Fin 6) : Sign := if block x = i then some (odd x) else none

theorem letterSign_value (K : Type) [Ring K] (i : Fin 3) (x : Fin 6) :
    signValue K (letterSign i x) = letter K (activeLetter i) x := by
  simp only [letterSign, letter, activeLetter, block_position, odd_position, Bool.true_and]
  by_cases h : block x = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rfl

def tileStep (data : ℕ × Sign) (i : Fin 3) : ℕ × Sign :=
  (data.1 / 6, signMul data.2 (letterSign i (radixDigit 6 data.1 0)))

def tileSign (word : List (Fin 3)) (index : ℕ) : Sign := (word.foldl tileStep (index, some false)).2

private theorem tileStep_primrec : Primrec₂ tileStep := by
  have quotient : Primrec fun p : (ℕ × Sign) × Fin 3 => p.1.1 / 6 :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 6)
  have digit : Primrec fun p : (ℕ × Sign) × Fin 3 => radixDigit 6 p.1.1 0 :=
    (radixDigit_primrec 6).comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)
  have sign : Primrec fun p : Sign × Fin 3 × Fin 6 => signMul p.1 (letterSign p.2.1 p.2.2) :=
    Primrec.dom_finite _
  exact (quotient.pair (sign.comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair digit)))).to₂

theorem tileSign_primrec : Primrec₂ tileSign :=
  (Primrec.snd.comp (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const (some false : Sign)))
    (tileStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to₂

/-- The ordinary equality loop tensor on the six values. -/
def payload (K : Type) [Semiring K] : Signature K 6 :=
  Medial.loopTensor (fun x y => if x = y then 1 else 0)

/-- The number of supported planar smoothings of the four values. -/
def smoothingCount (a : Fin 4 → Fin 6) : Fin 3 :=
  ⟨(if a 0 = a 1 ∧ a 2 = a 3 then 1 else 0) + (if a 0 = a 3 ∧ a 1 = a 2 then 1 else 0), by
    split_ifs <;> decide⟩

private theorem indicator_pair (K : Type) [Semiring K] (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : K) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem smoothingCount_value (K : Type) [Semiring K] (a : Fin 4 → Fin 6) :
    ((smoothingCount a).val : K) = (payload K).table a := by
  simp only [smoothingCount, payload, Medial.loopTensor, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact congrArg₂ (· + ·) (indicator_pair K _ _) (indicator_pair K _ _)

def smoothingIndex (index : ℕ) : Fin 3 :=
  smoothingCount (finFunctionFinEquiv.symm ⟨index % (6 ^ 4), by omega⟩)

private theorem smoothingIndex_primrec : Primrec smoothingIndex :=
  (Primrec.dom_finite fun i : Fin (6 ^ 4) => smoothingCount (finFunctionFinEquiv.symm i)).comp
    (Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const _)))

private theorem smoothingIndex_value (a : Fin 4 → Fin 6) :
    smoothingIndex (finFunctionFinEquiv a).val = smoothingCount a := by
  unfold smoothingIndex
  rw [show (⟨(finFunctionFinEquiv a).val % (6 ^ 4), by omega⟩ : Fin (6 ^ 4)) = finFunctionFinEquiv a from
    Fin.ext (Nat.mod_eq_of_lt (finFunctionFinEquiv a).isLt), Equiv.symm_apply_apply]

/-- Index a signed smoothing count in `[0, 1, -1, 2, -2]`. -/
def entryIndex (s : Sign) (r : Fin 3) : ℕ :=
  match s with
  | none => 0
  | some negative => if r = 0 then 0 else 2 * r.val - if negative then 0 else 1

private theorem entryIndex_value (s : Sign) (r : Fin 3) :
    setting.entries.getD (entryIndex s r) 0 = signValue Qbar s * (r.val : Qbar) := by
  rcases s with _ | s
  · simp [entryIndex, signValue]
  · cases s <;> fin_cases r <;> norm_num [entryIndex, signValue]

/-- The positive-arity code for one tile. -/
def tileCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 6 (successorArity (word.length - 1)) fun i => entryIndex (tileSign word i) 1

def switchIndex (word : List (Fin 3)) (i : ℕ) : ℕ :=
  entryIndex (tileSign word (i % 6 ^ word.length)) (smoothingIndex (i / 6 ^ word.length))

private theorem switchIndex_primrec : Primrec₂ switchIndex := by
  have base : Primrec fun p : List (Fin 3) × ℕ => 6 ^ p.1.length :=
    Primrec.nat_pow.comp (Primrec.const 6) (Primrec.list_length.comp Primrec.fst)
  have front := tileSign_primrec.comp Primrec.fst (Primrec.nat_mod.comp Primrec.snd base)
  have rear := smoothingIndex_primrec.comp (Primrec.nat_div.comp Primrec.snd base)
  exact ((Primrec.dom_finite fun p : Sign × Fin 3 => entryIndex p.1 p.2).comp (front.pair rear)).to₂

/-- The dense code of the signed tile followed by the equality loop tensor. -/
def switchCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 6 (successorArity (word.length + 3)) (switchIndex word)

theorem switchCode_primrec : Primrec switchCode :=
  denseTensorCode_primrec 6 (successorArity_primrec.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 3))) switchIndex_primrec

/-- The word tile uses the active character of each displayed generator. -/
def wordTile (K : Type) [CommRing K] (word : List (Fin 3)) : Signature K 6 :=
  ⟨word.length, fun x => ∏ i, letter K (activeLetter (word.get i)) (x i)⟩

theorem wordTile_eq_tile {Γ : Type} [Group Γ] (degrees : Fin 3 → Γ) (word : List (Fin 3)) :
    wordTile Qbar word = (lettering degrees).tile (activeLetter ∘ word.get) := rfl

/-- The switch table factors into the tile and the four exposed payload ports. -/
def tileLoop (K : Type) [CommRing K] (word : List (Fin 3)) : Signature K 6 :=
  ⟨word.length + 4, fun x => (wordTile K word).table (x ∘ Fin.castAdd 4) *
    (payload K).table (x ∘ Fin.natAdd word.length)⟩

theorem tileLoop_eq_tiledSwitch {Γ : Type} [Group Γ] (degrees : Fin 3 → Γ) (word : List (Fin 3)) :
    tileLoop Qbar word = Network.Caps.tiledSwitch (lettering degrees) activeLetter word (payload Qbar).table := rfl

private theorem radix_tail {k : ℕ} (state : Fin (k + 1) → Fin 6) :
    (finFunctionFinEquiv state).val / 6 = (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
  have split : (finFunctionFinEquiv state).val = (state 0).val +
      6 * (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Function.comp_apply,
      Finset.mul_sum, mul_left_comm]
  rw [split, Nat.add_mul_div_left _ _ (by decide : 0 < 6), Nat.div_eq_of_lt (state 0).isLt, zero_add]

private theorem fold_tileSign_value (word : List (Fin 3)) (x : Fin word.length → Fin 6) (s : Sign) :
    signValue Qbar ((word.foldl tileStep ((finFunctionFinEquiv x).val, s)).2) =
      signValue Qbar s * (wordTile Qbar word).table x := by
  induction word generalizing s with
  | nil => simp [wordTile]
  | cons a word ih =>
    rw [List.foldl_cons]
    change signValue Qbar ((word.foldl tileStep ((finFunctionFinEquiv x).val / 6,
      signMul s (letterSign a (radixDigit 6 (finFunctionFinEquiv x).val (0 : Fin (word.length + 1)).val)))).2) = _
    rw [radix_tail x, radixDigit_finFunctionFinEquiv x, ih, signValue_mul, letterSign_value]
    simp [wordTile, Fin.prod_univ_succ, mul_assoc]

theorem tileSign_value (word : List (Fin 3)) (x : Fin word.length → Fin 6) :
    signValue Qbar (tileSign word (finFunctionFinEquiv x).val) = (wordTile Qbar word).table x := by
  simpa only [tileSign, signValue, Bool.false_eq_true, ite_false, one_mul] using
    fold_tileSign_value word x (some false)

theorem wordTile_entries (word : List (Fin 3)) (x : Fin word.length → Fin 6) :
    (wordTile Qbar word).table x ∈ ({0, 1, -1} : Set Qbar) := by
  rw [← tileSign_value word x]
  rcases tileSign word (finFunctionFinEquiv x).val with _ | sign
  · simp [signValue]
  · cases sign <;> simp [signValue]

theorem decode_tileCode (word : List (Fin 3)) (nonempty : word ≠ []) :
    setting.tensor (tileCode word) = wordTile Qbar word := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons a word =>
    apply congrArg (Signature.mk (word.length + 1))
    funext x
    change Fin (word.length + 1) → Fin 6 at x
    refine (setting.tensor_denseTensorCode_table (successorArity word.length) _ x).trans ?_
    calc
      _ = signValue Qbar (tileSign (a :: word) (@finFunctionFinEquiv 6 (word.length + 1) x).val) * 1 :=
        entryIndex_value _ (1 : Fin 3)
      _ = _ := (mul_one _).trans (tileSign_value (a :: word) x)

theorem decode_switchCode (word : List (Fin 3)) : setting.tensor (switchCode word) = tileLoop Qbar word := by
  apply congrArg (Signature.mk (word.length + 4))
  funext x
  change Fin (word.length + 4) → Fin 6 at x
  refine (setting.tensor_denseTensorCode_table (successorArity (word.length + 3)) (switchIndex word) x).trans ?_
  let front := x ∘ Fin.castAdd 4
  let rear := x ∘ Fin.natAdd word.length
  change setting.entries.getD (switchIndex word (finFunctionFinEquiv x).val) 0 =
    (wordTile Qbar word).table front * (payload Qbar).table rear
  have split := radixIndex_add x
  have positive : 0 < 6 ^ word.length := Nat.pow_pos (by decide)
  have head : (finFunctionFinEquiv x).val % (6 ^ word.length) = (finFunctionFinEquiv front).val := by
    rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finFunctionFinEquiv front).isLt]
  have tail : (finFunctionFinEquiv x).val / (6 ^ word.length) = (finFunctionFinEquiv rear).val := by
    rw [split, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt (finFunctionFinEquiv front).isLt, zero_add]
  rw [switchIndex, head, tail, smoothingIndex_value, entryIndex_value, tileSign_value, smoothingCount_value]

end Undec.SixValues
