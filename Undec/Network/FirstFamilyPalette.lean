module

public import Undec.Network.FirstFamilyWire
public import Undec.Network.FirstFamilyWords
public import Undec.Network.SettingPresentations

/-! The bipartite first family, with entries in `{0, 1, 2}`. -/

@[expose] public section

namespace Undec.FirstFamily

open SmallPresentationStatements (FP)
open BooleanTensors

variable {n m : ℕ}

instance alphabetSize_neZero (n : ℕ) : NeZero (alphabetSize n) := ⟨by simp⟩

/-- The bipartite setting for the signed alphabet. -/
noncomputable def setting (n : ℕ) : Setting := ⟨.bipartite, alphabetSize n, [0, 1, 2]⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] setting

/-- The test-string tile followed by the four-port paired loop payload. -/
def signature (K : Type) [Semiring K] (w : Word n) : Signature K (alphabetSize n) :=
  let word := testString w
  ⟨word.length + 4, fun a =>
    if List.ofFn (a ∘ Fin.castAdd 4) = word then (payload K dual).table (a ∘ Fin.natAdd word.length) else 0⟩

/-- The switch, the relators and their inverses, and the single pairing. -/
def palette (P : FP n m) (K : Type) [Semiring K] (w : Word n) : Palette K (alphabetSize n) :=
  ⟨signature K w :: (backgroundWords P).map (fun v => tensor K (wordGate v)), [pairing K dual], false⟩

/-- The dense table of the unique structural tensor. -/
def pairingCode (n : ℕ) : TensorCode :=
  indexedCode (alphabetSize n) 2 fun a => wireEntry ℕ dual (a 0) (a 1)

/-- The codes of the fixed tiles and pairing. -/
def background (P : FP n m) : SetCode :=
  (wordCodes (alphabetSize n) (backgroundWords P) (fun _ h => backgroundWords_ne_nil P h), [pairingCode n])

/-- The dense switch code, using entry indices equal to the values `0`, `1`, and `2`. -/
def switch (w : Word n) : TensorCode :=
  indexedSwitchCode (alphabetSize n) 3 (fun a => (payload ℕ dual).table a) (testString w)

theorem switch_computable : Computable (switch : Word n → TensorCode) :=
  ((indexedSwitchCode_primrec (alphabetSize n) 3 (fun a => (payload ℕ dual).table a)).comp
    testString_primrec).to_comp

theorem switch_arity (w : Word n) : (switch w).1.val = 9 * w.length + 16 := by
  change (testString w).length + 4 = _
  rw [testString_length]

private theorem entry_getD (i : ℕ) (h : i ≤ 2) : ([0, 1, 2] : List Qbar).getD i 0 = i := by
  interval_cases i <;> norm_num

private theorem wireEntry_le_two {q : ℕ} (d : Fin q → Fin q) (x y : Fin q) :
    wireEntry ℕ d x y ≤ 2 := by
  unfold wireEntry
  split_ifs <;> decide

private theorem payload_le_two {q : ℕ} (d : Fin q → Fin q) (a : Fin 4 → Fin q) :
    (payload ℕ d).table a ≤ 2 := by
  rw [payload_table]
  unfold wireEntry
  split_ifs <;> decide

private theorem cast_wireEntry (K : Type) [Semiring K] {q : ℕ} (d : Fin q → Fin q) (x y : Fin q) :
    (wireEntry ℕ d x y : K) = wireEntry K d x y := by
  by_cases h : y = d x <;> simp [wireEntry, h]

private theorem cast_payload (K : Type) [Semiring K] {q : ℕ} (d : Fin q → Fin q) (a : Fin 4 → Fin q) :
    ((payload ℕ d).table a : K) = (payload K d).table a := by
  simp only [payload_table, Nat.cast_add, Nat.cast_mul, cast_wireEntry]

private theorem decode_pairingCode (n : ℕ) : (setting n).tensor (pairingCode n) = pairing Qbar dual := by
  rw [pairingCode, decode_indexedCode (setting n)]
  apply congrArg (Signature.mk 2 (K := Qbar) (d := alphabetSize n))
  funext x
  exact (entry_getD _ (wireEntry_le_two dual (x 0) (x 1))).trans (cast_wireEntry Qbar dual (x 0) (x 1))

theorem decode_switch (w : Word n) : (setting n).tensor (switch w) = signature Qbar w := by
  rw [switch, decode_indexedSwitchCode (setting n)]
  apply congrArg (Signature.mk ((testString w).length + 4) (K := Qbar) (d := alphabetSize n))
  funext a
  let tail := a ∘ Fin.natAdd (testString w).length
  change (if List.ofFn (a ∘ Fin.castAdd 4) = testString w then
    ([0, 1, 2] : List Qbar).getD ((payload ℕ dual).table tail) 0 else 0) =
    if List.ofFn (a ∘ Fin.castAdd 4) = testString w then (payload Qbar dual).table tail else 0
  rw [entry_getD _ (payload_le_two _ tail), cast_payload]

theorem family_eq (P : FP n m) (w : Word n) : (setting n).family (background P) (switch w) = palette P Qbar w := by
  have tiles := decode_wordCodes_of_entries (setting n) rfl rfl (backgroundWords P)
    (fun _ h => backgroundWords_ne_nil P h)
  change (⟨(setting n).tensor (switch w) :: (background P).1.map (setting n).tensor,
    [(setting n).tensor (pairingCode n)], false⟩ : Palette Qbar (alphabetSize n)) = _
  rw [decode_switch, decode_pairingCode]
  exact congrArg (fun l => (⟨signature Qbar w :: l, [pairing Qbar dual], false⟩ :
    Palette Qbar (alphabetSize n))) tiles

private theorem map_wireEntry {K E : Type} [Semiring K] [Semiring E] (f : K →+* E)
    {q : ℕ} (d : Fin q → Fin q) (x y : Fin q) : f (wireEntry K d x y) = wireEntry E d x y := by
  by_cases h : y = d x <;> simp [wireEntry, h]

/-- The working coefficient field is rational for the first family. -/
noncomputable def workingPresentation (P : FP n m) (w : Word n) : Presentation (alphabetSize n) :=
  Presentation.rational (palette P ℚ w)

@[simp] theorem workingPresentation_denotation (P : FP n m) (w : Word n) :
    (workingPresentation P w).denotation = palette P Qbar w := by
  let f : ℚ →+* Qbar := algebraMap ℚ Qbar
  have wire : (pairing ℚ (dual (n := n))).map f = pairing Qbar dual := by
    apply congrArg (Signature.mk 2 (K := Qbar) (d := alphabetSize n))
    funext x
    change Fin 2 → Fin (alphabetSize n) at x
    exact map_wireEntry f dual (x 0) (x 1)
  have pay (a : Fin 4 → Fin (alphabetSize n)) :
      f ((payload ℚ dual).table a) = (payload Qbar dual).table a := by
    simp only [payload_table, map_add, map_mul, map_wireEntry]
  have sig : (signature ℚ w).map f = signature Qbar w := by
    apply congrArg (Signature.mk ((testString w).length + 4) (K := Qbar) (d := alphabetSize n))
    funext x
    change Fin ((testString w).length + 4) → Fin (alphabetSize n) at x
    let tail : Fin 4 → Fin (alphabetSize n) := x ∘ Fin.natAdd (testString w).length
    change f (if List.ofFn (x ∘ Fin.castAdd 4) = testString w then (payload ℚ dual).table tail else 0) =
      if List.ofFn (x ∘ Fin.castAdd 4) = testString w then (payload Qbar dual).table tail else 0
    rw [apply_ite f, map_zero, pay tail]
  change (palette P ℚ w).map f = _
  simp only [palette, Palette.map, List.map_cons, sig, wire, List.map_nil, List.map_map,
    Function.comp_def, map_tensor]

/-- In the standard lettering the switch is exactly a tile with the paired loop payload. -/
theorem signature_eq_tiledSwitch {Γ : Type} (deg : Fin (alphabetSize n) → Γ) (w : Word n) :
    signature Qbar w = Network.Caps.tiledSwitch (Lettering.standard (alphabetSize n) deg) id
      (testString w) (payload Qbar dual).table := by
  let word := testString w
  apply congrArg (Signature.mk (word.length + 4) (K := Qbar) (d := alphabetSize n))
  funext x
  change (if List.ofFn (x ∘ Fin.castAdd 4) = word then
    (payload Qbar dual).table (x ∘ Fin.natAdd word.length) else 0) =
      ((Lettering.standard (alphabetSize n) deg).tile word.get).table (x ∘ Fin.castAdd 4) *
        (payload Qbar dual).table (x ∘ Fin.natAdd word.length)
  have tables : ((Lettering.standard (alphabetSize n) deg).tile word.get).table =
      (tensor Qbar (wordGate word)).table :=
    (eq_of_heq (Signature.mk.inj (Lettering.standard_wordTile deg word)).2).symm
  rw [tables]
  change (if List.ofFn (x ∘ Fin.castAdd 4) = word then _ else _) =
    (if decide (List.ofFn (x ∘ Fin.castAdd 4) = word) = true then 1 else 0) * _
  simp only [decide_eq_true_eq]
  split_ifs <;> simp

end Undec.FirstFamily
