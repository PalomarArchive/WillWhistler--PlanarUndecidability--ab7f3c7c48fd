module

public import Undec.Network.DenseTensors
public import Undec.Network.Lettering

/-! Codes for zero-one tensors and for a literal word followed by a fixed selector. -/

@[expose] public section

namespace Undec.BooleanTensors

variable {q k : ℕ}

/-- A signature taking the values zero and one according to a Boolean table. -/
def tensor (K : Type) [Zero K] [One K] {q k : ℕ} (table : (Fin k → Fin q) → Bool) : Signature K q :=
  ⟨k, fun x => if table x then 1 else 0⟩

@[simp] theorem map_tensor {K E : Type} [Semiring K] [Semiring E] (f : K →+* E)
    (table : (Fin k → Fin q) → Bool) : (tensor K table).map f = tensor E table := by
  apply congrArg (Signature.mk k (K := E) (d := q))
  funext a
  change f (if table a then 1 else 0) = _
  cases table a <;> simp

/-- List a fixed table of entry indices in radix order. -/
def indexedTableEntries (table : (Fin k → Fin q) → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (q ^ k) => table (finFunctionFinEquiv.symm i)

/-- Encode a positive-arity table whose values index the setting's entry list. -/
def indexedCode (q : ℕ) (arity : ℕ+) (table : (Fin arity.val → Fin q) → ℕ) : TensorCode :=
  (arity, indexedTableEntries table)

private theorem indexedTableEntries_getD (table : (Fin k → Fin q) → ℕ) (x : Fin k → Fin q) :
    (indexedTableEntries table).getD (finFunctionFinEquiv x).val 0 = table x := by
  have inside : (finFunctionFinEquiv x).val < (indexedTableEntries table).length := by
    simpa [indexedTableEntries] using (finFunctionFinEquiv x).isLt
  rw [List.getD_eq_getElem _ _ inside]
  simp only [indexedTableEntries, List.getElem_ofFn]
  change table (finFunctionFinEquiv.symm (finFunctionFinEquiv x)) = table x
  rw [Equiv.symm_apply_apply]

theorem decode_indexedCode (s : Setting) (arity : ℕ+) (table : (Fin arity.val → Fin s.domain) → ℕ) :
    s.tensor (indexedCode s.domain arity table) = ⟨arity, fun x => s.entries.getD (table x) 0⟩ := by
  apply congrArg (Signature.mk arity.val (K := Qbar) (d := s.domain))
  funext x
  exact congrArg (fun i => s.entries.getD i 0) (indexedTableEntries_getD table x)

/-- The fixed Boolean table in radix order. -/
def tableEntries (table : (Fin k → Fin q) → Bool) : List ℕ :=
  indexedTableEntries fun x => (table x).toNat

def code (q : ℕ) (arity : ℕ+) (table : (Fin arity.val → Fin q) → Bool) : TensorCode :=
  (arity, tableEntries table)

theorem decode_code_of_entries (s : Setting) (zero : s.entries.getD 0 0 = 0) (one : s.entries.getD 1 0 = 1)
    (arity : ℕ+) (table : (Fin arity.val → Fin s.domain) → Bool) :
    s.tensor (code s.domain arity table) = tensor Qbar table := by
  change s.tensor (indexedCode s.domain arity (fun x => (table x).toNat)) = _
  rw [decode_indexedCode]
  apply congrArg (Signature.mk arity.val (K := Qbar) (d := s.domain))
  funext x
  cases table x <;> assumption

theorem decode_code (s : Setting) (entries : s.entries = [0, 1]) (arity : ℕ+)
    (table : (Fin arity.val → Fin s.domain) → Bool) :
    s.tensor (code s.domain arity table) = tensor Qbar table :=
  decode_code_of_entries s (by rw [entries]; rfl) (by rw [entries]; rfl) arity table

/-- Indicator tensor of a fixed literal word. -/
def wordGate (word : List (Fin q)) (x : Fin word.length → Fin q) : Bool := decide (List.ofFn x = word)

def wordCode (q : ℕ) (word : List (Fin q)) (nonempty : word ≠ []) : TensorCode :=
  code q ⟨word.length, List.length_pos_iff.mpr nonempty⟩ (wordGate word)

theorem decode_wordCode (s : Setting) (entries : s.entries = [0, 1])
    (word : List (Fin s.domain)) (nonempty : word ≠ []) :
    s.tensor (wordCode s.domain word nonempty) = tensor Qbar (wordGate word) :=
  decode_code s entries _ _

def wordCodes (q : ℕ) (words : List (List (Fin q))) (nonempty : ∀ w ∈ words, w ≠ []) : List TensorCode :=
  words.attach.map fun w => wordCode q w.val (nonempty w.val w.property)

theorem decode_wordCodes_of_entries (s : Setting) (zero : s.entries.getD 0 0 = 0) (one : s.entries.getD 1 0 = 1)
    (words : List (List (Fin s.domain))) (nonempty : ∀ w ∈ words, w ≠ []) :
    (wordCodes s.domain words nonempty).map s.tensor = words.map fun w => tensor Qbar (wordGate w) := by
  rw [wordCodes, List.map_map]
  calc
    _ = words.attach.map ((fun w => tensor Qbar (wordGate w)) ∘ Subtype.val) :=
      List.map_congr_left fun w _ => decode_code_of_entries s zero one
        ⟨w.val.length, List.length_pos_iff.mpr (nonempty w.val w.property)⟩ (wordGate w.val)
    _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]

theorem decode_wordCodes (s : Setting) (entries : s.entries = [0, 1])
    (words : List (List (Fin s.domain))) (nonempty : ∀ w ∈ words, w ≠ []) :
    (wordCodes s.domain words nonempty).map s.tensor = words.map fun w => tensor Qbar (wordGate w) :=
  decode_wordCodes_of_entries s (by rw [entries]; rfl) (by rw [entries]; rfl) words nonempty

/-- Constrain the first ports to spell a word and evaluate a fixed table on the rest. -/
def switchGate (word : List (Fin q)) (table : (Fin k → Fin q) → Bool)
    (x : Fin (word.length + k) → Fin q) : Bool :=
  wordGate word (x ∘ Fin.castAdd k) && table (x ∘ Fin.natAdd word.length)

/-- Read the first `n` base-`q` digits of an assignment index. -/
def readWord [NeZero q] (n index : ℕ) : List (Fin q) :=
  (List.range n).map (radixDigit q index)

private theorem readWord_primrec (q : ℕ) [NeZero q] : Primrec₂ (readWord (q := q)) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    ((radixDigit_primrec q).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private theorem readWord_index [NeZero q] (x : Fin (k + r) → Fin q) :
    readWord (q := q) k (finFunctionFinEquiv x).val = List.ofFn (x ∘ Fin.castAdd r) := by
  apply List.ext_getElem
  · simp [readWord]
  · intro i hi hj
    unfold readWord at hi ⊢
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact radixDigit_finFunctionFinEquiv x (Fin.castAdd r ⟨i, by simpa using hj⟩)

/-- Read an entry of the fixed table where the leading digits spell `word`. -/
def switchEntry (q : ℕ) [NeZero q] (last : List ℕ) (word : List (Fin q)) (index : ℕ) : ℕ :=
  if readWord (q := q) word.length index = word then last.getD (index / q ^ word.length) 0 else 0

/-- Use a literal word of variable length and a fixed, positive-arity table of entry indices. -/
def indexedSwitchCode (q : ℕ) [NeZero q] (k : ℕ) (table : (Fin (k + 1) → Fin q) → ℕ)
    (word : List (Fin q)) : TensorCode :=
  denseTensorCode q (successorArity (word.length + k)) (switchEntry q (indexedTableEntries table) word)

theorem indexedSwitchCode_primrec (q : ℕ) [NeZero q] (k : ℕ) (table : (Fin (k + 1) → Fin q) → ℕ) :
    Primrec (indexedSwitchCode q k table) := by
  apply denseTensorCode_primrec q (successorArity_primrec.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const k)))
  have len : Primrec (fun p : List (Fin q) × ℕ => p.1.length) := Primrec.list_length.comp Primrec.fst
  have hp := (readWord_primrec q).comp len Primrec.snd
  have hpower := Primrec.nat_pow.comp (Primrec.const q) len
  have hi := Primrec.nat_div.comp Primrec.snd hpower
  have hd := Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const (indexedTableEntries table)) hi)
    (Primrec.const 0)
  exact ((Primrec.ite (Primrec.eq.comp hp Primrec.fst) hd (Primrec.const 0)).to₂.of_eq
    (fun word index => by simp [switchEntry, List.getD_eq_getElem?_getD]))

theorem decode_indexedSwitchCode (s : Setting) [NeZero s.domain]
    (k : ℕ) (table : (Fin (k + 1) → Fin s.domain) → ℕ) (word : List (Fin s.domain)) :
    s.tensor (indexedSwitchCode s.domain k table word) =
      ⟨word.length + (k + 1), fun x =>
        if List.ofFn (x ∘ Fin.castAdd (k + 1)) = word then
          s.entries.getD (table (x ∘ Fin.natAdd word.length)) 0 else s.entries.getD 0 0⟩ := by
  let arity := successorArity (word.length + k)
  let last := indexedTableEntries table
  have pointwise (x : Fin (word.length + (k + 1)) → Fin s.domain) :
      (s.tensor (denseTensorCode s.domain arity (switchEntry s.domain last word))).table x =
        if List.ofFn (x ∘ Fin.castAdd (k + 1)) = word then
          s.entries.getD (table (x ∘ Fin.natAdd word.length)) 0 else s.entries.getD 0 0 := by
    refine (s.tensor_denseTensorCode_table arity (switchEntry s.domain last word) x).trans ?_
    change s.entries.getD (switchEntry s.domain last word (finFunctionFinEquiv x).val) 0 = _
    let tail : Fin (k + 1) → Fin s.domain := x ∘ Fin.natAdd word.length
    have rightIndex : (finFunctionFinEquiv x).val / s.domain ^ word.length =
        (finFunctionFinEquiv tail).val := by
      rw [radixIndex_add (k := word.length) (r := k + 1),
        Nat.add_mul_div_left _ _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne s.domain)) _),
        Nat.div_eq_of_lt (finFunctionFinEquiv (x ∘ Fin.castAdd (k + 1))).isLt, zero_add]
    rw [switchEntry, readWord_index, rightIndex]
    by_cases h : List.ofFn (x ∘ Fin.castAdd (k + 1)) = word
    · simp only [ite_eq_left h, last, indexedTableEntries_getD, tail]
    · simp only [h, ite_false]
  exact congrArg (Signature.mk arity.val (K := Qbar) (d := s.domain)) (funext pointwise)

/-- Encode a word prefix followed by a fixed Boolean table. -/
def switchCode (q : ℕ) [NeZero q] (k : ℕ) (table : (Fin (k + 1) → Fin q) → Bool)
    (word : List (Fin q)) : TensorCode :=
  indexedSwitchCode q k (fun x => (table x).toNat) word

theorem switchCode_primrec (q : ℕ) [NeZero q] (k : ℕ) (table : (Fin (k + 1) → Fin q) → Bool) :
    Primrec (switchCode q k table) :=
  indexedSwitchCode_primrec q k (fun x => (table x).toNat)

theorem decode_switchCode (s : Setting) [NeZero s.domain] (entries : s.entries = [0, 1])
    (k : ℕ) (table : (Fin (k + 1) → Fin s.domain) → Bool) (word : List (Fin s.domain)) :
    s.tensor (switchCode s.domain k table word) = tensor Qbar (switchGate word table) := by
  rw [switchCode, decode_indexedSwitchCode]
  apply congrArg (Signature.mk (word.length + (k + 1)) (K := Qbar) (d := s.domain))
  funext x
  rw [entries]
  by_cases hword : List.ofFn (x ∘ Fin.castAdd (k + 1)) = word
  · simp only [ite_eq_left hword, switchGate, wordGate, decide_eq_true hword, Bool.true_and]
    cases table (x ∘ Fin.natAdd word.length) <;> rfl
  · simp [hword, switchGate, wordGate]

end Undec.BooleanTensors
