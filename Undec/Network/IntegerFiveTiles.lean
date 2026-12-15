module

public import Undec.Network.FiveValuePalette
public import Undec.Network.IntegerFiveCubic
public import Undec.Network.SettingPresentations

/-! The real tiles of Theorem 9.20 and their dense codes over the rationals. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open FiveValues
open scoped BigOperators

local instance : Primcodable (ZMod 2) := (inferInstance : Primcodable (Fin 2))
local instance : Primcodable (ZMod 3) := (inferInstance : Primcodable (Fin 3))

/-- A phase is conjugated by inverting its exponent and keeping its sign. -/
def conjugateEntry (a : Entry) : Entry := a.map fun p => (p.1, -p.2)

private theorem conjugateEntry_mul (a b : Entry) :
    conjugateEntry (entryMul a b) = entryMul (conjugateEntry a) (conjugateEntry b) := by
  rcases a with _ | ⟨s, u⟩ <;> rcases b with _ | ⟨t, v⟩ <;> simp [conjugateEntry, entryMul, add_comm]

theorem letterEntry_dual (i : Fin 3) (x : Fin 5) :
    letterEntry (dualIndex i) x = conjugateEntry (letterEntry i x) := by
  fin_cases i <;> fin_cases x <;> decide

private theorem fold_conjugate (word : List (Fin 3)) (index : ℕ) (e : Entry) :
    ((word.map dualIndex).foldl tileStep (index, conjugateEntry e)).2 =
      conjugateEntry ((word.foldl tileStep (index, e)).2) := by
  induction word generalizing index e with
  | nil => rfl
  | cons a word ih =>
    simp only [List.map_cons, List.foldl_cons, tileStep, letterEntry_dual, ← conjugateEntry_mul]
    exact ih _ _

theorem tileEntry_dual (word : List (Fin 3)) (index : ℕ) :
    tileEntry (word.map dualIndex) index = conjugateEntry (tileEntry word index) :=
  fold_conjugate word index entryOne

/-- The entry of the signed difference, in the order `0, 1, -1`. -/
def signedIndex : Entry → ℕ
  | none => 0
  | some (a, b) => if b = 0 then 0 else if (a = 0 ↔ b = 1) then 1 else 2

def signedEntry (a : Entry) : ℤ := ([0, 1, -1] : List ℤ).getD (signedIndex a) 0

theorem signedEntry_mem (a : Entry) : signedEntry a ∈ ({0, 1, -1} : Set ℤ) := by
  rcases a with _ | ⟨s, b⟩
  · simp [signedEntry, signedIndex]
  · fin_cases s <;> fin_cases b <;> decide

theorem phaseDifference_ne_zero {ω : Qbar} (primitive : IsPrimitiveRoot ω 3) : ω - ω ^ 2 ≠ 0 := by
  intro zero
  have factor : ω * (ω - 1) = 0 := by linear_combination -zero
  have one := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (primitive.ne_zero (by decide)))
  exact primitive.ne_one (by decide) one

theorem signedEntry_eq_difference (ω : Qbar) (primitive : IsPrimitiveRoot ω 3) (a : Entry) :
    (signedEntry a : Qbar) = (entryValue ω a - entryValue ω (conjugateEntry a)) / (ω - ω ^ 2) := by
  have nonzero := phaseDifference_ne_zero primitive
  rcases a with _ | ⟨s, b⟩
  · simp [signedEntry, signedIndex, entryValue, conjugateEntry]
  · have s00 : signedEntry (some (0, 0)) = 0 := by decide
    have s01 : signedEntry (some (0, 1)) = 1 := by decide
    have s02 : signedEntry (some (0, 2)) = -1 := by decide
    have s10 : signedEntry (some (1, 0)) = 0 := by decide
    have s11 : signedEntry (some (1, 1)) = -1 := by decide
    have s12 : signedEntry (some (1, 2)) = 1 := by decide
    fin_cases s <;> fin_cases b
    · change (signedEntry (some (0, 0)) : Qbar) =
        (((-1 : Qbar) ^ 0 * ω ^ 0) - (-1) ^ 0 * ω ^ 0) / (ω - ω ^ 2)
      rw [s00]
      simp
    · change (signedEntry (some (0, 1)) : Qbar) =
        (((-1 : Qbar) ^ 0 * ω ^ 1) - (-1) ^ 0 * ω ^ 2) / (ω - ω ^ 2)
      rw [s01]
      norm_num [div_self nonzero]
    · change (signedEntry (some (0, 2)) : Qbar) =
        (((-1 : Qbar) ^ 0 * ω ^ 2) - (-1) ^ 0 * ω ^ 1) / (ω - ω ^ 2)
      rw [s02]
      norm_num [eq_div_iff nonzero]
    · change (signedEntry (some (1, 0)) : Qbar) =
        (((-1 : Qbar) ^ 1 * ω ^ 0) - (-1) ^ 1 * ω ^ 0) / (ω - ω ^ 2)
      rw [s10]
      simp
    · change (signedEntry (some (1, 1)) : Qbar) =
        (((-1 : Qbar) ^ 1 * ω ^ 1) - (-1) ^ 1 * ω ^ 2) / (ω - ω ^ 2)
      rw [s11]
      norm_num [eq_div_iff nonzero]
      ring
    · change (signedEntry (some (1, 2)) : Qbar) =
        (((-1 : Qbar) ^ 1 * ω ^ 2) - (-1) ^ 1 * ω ^ 1) / (ω - ω ^ 2)
      rw [s12]
      norm_num [eq_div_iff nonzero]
      ring

/-- A real word tile has the rational entry obtained from each sign and phase. -/
noncomputable def realTile (word : List (Fin 3)) : Signature Qbar 5 :=
  ⟨word.length, fun x => signedEntry (tileEntry word (finFunctionFinEquiv x).val)⟩

private theorem assignment_index_cast {q n m : ℕ} (eq : m = n) (x : Fin n → Fin q) :
    (finFunctionFinEquiv (x ∘ Fin.cast eq)).val = (finFunctionFinEquiv x).val := by
  subst m
  rfl

private theorem flipped_tile_table {G : Type} [Group G] (A : FiveValues.Alphabet G)
    (ω : Qbar) (primitive : IsPrimitiveRoot ω 3) (word : List (Fin 3)) (x : Fin word.length → Fin 5) :
    (A.wordTile ω primitive (word.map dualIndex)).table (x ∘ Fin.cast (List.length_map _)) =
      ((A.lettering ω primitive).tile (fun i => activeLetter (dualIndex (word.get i)))).table x := by
  change (∏ i : Fin (word.map dualIndex).length,
    (A.lettering ω primitive).letter (activeLetter ((word.map dualIndex).get i))
      (x (i.cast (List.length_map _)))) =
    ∏ i : Fin word.length, (A.lettering ω primitive).letter (activeLetter (dualIndex (word.get i))) (x i)
  apply Fintype.prod_equiv (finCongr (List.length_map _))
  intro i
  simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast]

/-- The rational table equals the difference of the Fourier tile and its
conjugate, divided by the common nonzero phase difference. -/
theorem realTile_formula {G : Type} [Group G] (A : FiveValues.Alphabet G) (ω : Qbar)
    (primitive : IsPrimitiveRoot ω 3) (word : List (Fin 3)) (x : Fin word.length → Fin 5) :
    (realTile word).table x =
      (((A.lettering ω primitive).tile (fun i => activeLetter (word.get i))).table x -
        ((A.lettering ω primitive).tile (fun i => activeLetter (dualIndex (word.get i)))).table x) /
        (ω - ω ^ 2) := by
  change (signedEntry (tileEntry word (finFunctionFinEquiv x).val) : Qbar) = _
  have flipped := A.tileEntry_value ω primitive (word.map dualIndex)
    (x ∘ Fin.cast (List.length_map _))
  rw [assignment_index_cast, tileEntry_dual] at flipped
  have second := flipped.trans (flipped_tile_table A ω primitive word x)
  rw [signedEntry_eq_difference ω primitive, second, A.tileEntry_value ω primitive word x]
  rfl

/-- The two word configurations are the only possible nonzero coefficients. -/
theorem realTile_coefficient {G : Type} [Group G] (A : FiveValues.Alphabet G) (ω : Qbar)
    (primitive : IsPrimitiveRoot ω 3) (word : List (Fin 3)) (a : Fin word.length → Fin 5) :
    (A.lettering ω primitive).coefficient (realTile word) a =
      ((if (fun i => activeLetter (word.get i)) = a then 1 else 0) -
        (if (fun i => activeLetter (dualIndex (word.get i))) = a then 1 else 0)) / (ω - ω ^ 2) := by
  classical
  let L := A.lettering ω primitive
  let first (i : Fin word.length) := activeLetter (word.get i)
  let second (i : Fin word.length) := activeLetter (dualIndex (word.get i))
  have linear : L.coefficient (realTile word) a =
      (L.coefficient (L.tile first) a - L.coefficient (L.tile second) a) / (ω - ω ^ 2) := by
    unfold Lettering.coefficient Signature.onLetters
    change (∑ x : Fin word.length → Fin 5, (realTile word).table x * ∏ i, L.dualLetter (a i) (x i)) = _
    simp_rw [realTile_formula A ω primitive word, div_mul_eq_mul_div, sub_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib]
    rfl
  exact linear.trans (by rw [Lettering.coefficient_tile, Lettering.coefficient_tile])

theorem activeLetter_injective : Function.Injective activeLetter := by decide

/-- Any word containing a non-self-dual character gives a nonzero real tile. -/
theorem realTile_nonzero {G : Type} [Group G] (A : FiveValues.Alphabet G) (ω : Qbar)
    (primitive : IsPrimitiveRoot ω 3) {word : List (Fin 3)}
    (active : ∃ i : Fin word.length, word.get i ≠ 0) : (realTile word).table ≠ 0 := by
  classical
  let first (i : Fin word.length) := activeLetter (word.get i)
  have different : (fun i : Fin word.length => activeLetter (dualIndex (word.get i))) ≠ first := by
    obtain ⟨i, hi⟩ := active
    intro same
    have fixed := activeLetter_injective (congrFun same i)
    have onlyZero : ∀ j : Fin 3, dualIndex j = j → j = 0 := by decide
    exact hi (onlyZero _ fixed)
  intro zero
  have coefficient := realTile_coefficient A ω primitive word first
  have nz : (1 : Qbar) / (ω - ω ^ 2) ≠ 0 := one_div_ne_zero (phaseDifference_ne_zero primitive)
  apply nz
  unfold Lettering.coefficient Signature.onLetters at coefficient
  simp only [zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ite_eq_right different,
    ite_eq_left (show (fun i : Fin word.length => activeLetter (word.get i)) = first from rfl),
    sub_zero] at coefficient
  exact coefficient.symm

/-- The dense code uses exactly the three integer symbols of the palette. -/
def tileCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 5 (successorArity (word.length - 1)) (fun j => signedIndex (tileEntry word j))

theorem tileCode_primrec : Primrec tileCode := by
  have arity : Primrec (fun word : List (Fin 3) => successorArity (word.length - 1)) :=
    successorArity_primrec.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
  have values : Primrec₂ (fun word j => signedIndex (tileEntry word j)) :=
    ((Primrec.dom_finite signedIndex).comp tileEntry_primrec).to₂
  exact denseTensorCode_primrec 5 arity values

noncomputable abbrev setting : Setting := ⟨.csp, 5, [0, 1, -1]⟩

theorem tensor_tileCode (word : List (Fin 3)) (nonempty : word ≠ []) :
    setting.tensor (tileCode word) = realTile word := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons head word =>
    apply congrArg (Signature.mk (word.length + 1))
    funext x
    change Fin (word.length + 1) → Fin 5 at x
    let i := signedIndex (tileEntry (head :: word) (finFunctionFinEquiv x).val)
    calc
      _ = setting.entries.getD i 0 := setting.tensor_denseTensorCode_table (successorArity word.length) _ x
      _ = _ := by
        change ([0, 1, -1] : List Qbar).getD i 0 = (([0, 1, -1] : List ℤ).getD i 0 : Qbar)
        rw [show ([0, 1, -1] : List Qbar) = ([0, 1, -1] : List ℤ).map Int.cast from by norm_num]
        simpa only [Int.cast_zero] using (List.getD_map (l := ([0, 1, -1] : List ℤ))
          (d := (0 : ℤ)) (n := i) (Int.cast : ℤ → Qbar))

noncomputable def presentation (c : SetCode) : Presentation 5 :=
  Presentation.rational (setting.paletteWithEntries [0, 1, -1] c)

@[simp] theorem presentation_denotation (c : SetCode) : (presentation c).denotation = setting.palette c :=
  setting.map_paletteWithEntries [0, 1, -1] (algebraMap ℚ Qbar) (by simp) c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2_000_000 in
theorem realTile_cubic : realTile [1, 1, 1] = cubicTensor Qbar := by
  apply congrArg (Signature.mk 3)
  funext x
  have entries : ∀ x : Fin 3 → Fin 5,
      signedEntry (tileEntry [1, 1, 1] (finFunctionFinEquiv x).val) = cubicEntry x := by decide
  rw [entries]

end Undec.IntegerFiveValues
