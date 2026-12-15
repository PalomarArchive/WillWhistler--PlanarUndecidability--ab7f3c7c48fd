module

public import Undec.Network.Reflection.ThreeLettering
public import Undec.Network.Reflection.Code
public import Undec.Network.Reflection.WorkingField
public import Undec.Network.CapAttachment
public import Undec.Network.DenseTensors

/-! The finite-entry dense codes for the reflected three-value Holant family. -/

@[expose] public section

namespace Undec.Reflection.Three

open SmallPresentationStatements (FP Word)
open ReflectedHNN (threeDual threeCappingString threeCappingString_ne_nil threeTestString)
open scoped BigOperators

abbrev Entry := Option (Fin 4)

private def entryIndex : Entry → ℕ
  | none => 0
  | some j => (![1, 3, 2, 4] : Fin 4 → ℕ) j

private noncomputable def entryValue (i : Qbar) : Entry → Qbar
  | none => 0
  | some j => i ^ j.val

private def entryMul : Entry → Entry → Entry
  | some a, some b => some (a + b)
  | _, _ => none

private theorem entryValue_mul (i : Qbar) (hi : IsPrimitiveRoot i 4) (a b : Entry) :
    entryValue i (entryMul a b) = entryValue i a * entryValue i b := by
  cases a with
  | none => simp [entryValue, entryMul]
  | some a =>
    cases b with
    | none => simp [entryValue, entryMul]
    | some b => simp [entryValue, entryMul, Fin.val_add, Fourier.pow_mod_eq i hi.pow_eq_one, pow_add]

private theorem entryIndex_value (i : Qbar) (hi : IsPrimitiveRoot i 4) (a : Entry) :
    (reflectionHolantSetting i).entries.getD (entryIndex a) 0 = entryValue i a := by
  cases a with
  | none => rfl
  | some a =>
    fin_cases a <;> norm_num [reflectionHolantSetting, entryIndex, entryValue, fourthRoot_sq i hi]
    rw [pow_succ, fourthRoot_sq i hi]
    ring

private def letterEntry : Fin 3 → Fin 3 → Entry :=
  ![![some 0, some 1, none], ![some 0, some 3, none], ![none, none, some 0]]

private theorem letterEntry_value (i : Qbar) (hi : IsPrimitiveRoot i 4) (a x : Fin 3) :
    entryValue i (letterEntry a x) = letter i a x := by
  fin_cases a <;> fin_cases x <;> norm_num [letterEntry, entryValue, letter]
  rw [pow_succ, fourthRoot_sq i hi]
  ring

private def tileStep (acc : ℕ × Entry) (a : Fin 3) : ℕ × Entry :=
  (acc.1 / 3, entryMul acc.2 (letterEntry a (radixDigit 3 acc.1 0)))

private def tileEntry (word : List (Fin 3)) (index : ℕ) : Entry :=
  (word.foldl tileStep (index, some 0)).2

private theorem tileStep_primrec : Primrec₂ tileStep := by
  have hp : Primrec fun a : (ℕ × Entry) × Fin 3 => a.1.1 / 3 :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun a : (ℕ × Entry) × Fin 3 => radixDigit 3 a.1.1 0 :=
    (radixDigit_primrec 3).comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)
  have hm : Primrec fun a : Entry × Fin 3 × Fin 3 => entryMul a.1 (letterEntry a.2.1 a.2.2) :=
    Primrec.dom_finite _
  exact (hp.pair (hm.comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair hd)))).to₂

private theorem tileEntry_primrec : Primrec₂ tileEntry :=
  (Primrec.snd.comp (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const (some 0)))
    (tileStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to₂

/-- Encode the product of the coordinate values of the displayed letters. -/
@[no_expose]
def tileCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 3 (successorArity (word.length - 1)) fun j => entryIndex (tileEntry word j)

private def selectorIndex (j : ℕ) : ℕ :=
  Fourier.selectorEntry (m := 2) (n := 1) (finFunctionFinEquiv.symm ⟨j % (3 ^ 8), by omega⟩)

private theorem selectorIndex_primrec : Primrec selectorIndex := by
  let digit (j : ℕ) : Fin (3 ^ 8) := ⟨j % (3 ^ 8), by omega⟩
  have hd : Primrec digit := Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const _))
  have hs : Primrec fun j : Fin (3 ^ 8) =>
      Fourier.selectorEntry (m := 2) (n := 1) (finFunctionFinEquiv.symm j) := Primrec.dom_finite _
  exact hs.comp hd

private def switchIndex (word : List (Fin 3)) (j : ℕ) : ℕ :=
  if selectorIndex (j / 3 ^ word.length) = 1 then entryIndex (tileEntry word (j % 3 ^ word.length)) else 0

private theorem switchIndex_primrec : Primrec₂ switchIndex := by
  have exponent : Primrec fun a : List (Fin 3) × ℕ => 3 ^ a.1.length :=
    Primrec.nat_pow.comp (Primrec.const 3) (Primrec.list_length.comp Primrec.fst)
  have hs := selectorIndex_primrec.comp (Primrec.nat_div.comp Primrec.snd exponent)
  have hb := (Primrec.dom_finite entryIndex).comp
    (tileEntry_primrec.comp Primrec.fst (Primrec.nat_mod.comp Primrec.snd exponent))
  have condition : PrimrecPred (fun a : List (Fin 3) × ℕ => selectorIndex (a.2 / 3 ^ a.1.length) = 1) :=
    Primrec.eq.comp hs (Primrec.const 1)
  exact (Primrec.ite condition hb (Primrec.const 0)).to₂

/-- Encode the tile on the initial ports and the eight-port selector on the final ports. -/
@[no_expose]
def switchCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 3 (successorArity (word.length + 7)) (switchIndex word)

theorem switchCode_primrec : Primrec switchCode :=
  denseTensorCode_primrec 3 (successorArity_primrec.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 7))) switchIndex_primrec

private theorem radix_tail {k : ℕ} (state : Fin (k + 1) → Fin 3) :
    (finFunctionFinEquiv state).val / 3 = (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
  have split : (finFunctionFinEquiv state).val = (state 0).val +
      3 * (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Function.comp_apply,
      Finset.mul_sum, mul_left_comm]
  rw [split, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt (state 0).isLt, zero_add]

set_option allowUnsafeReducibility true in
attribute [local reducible] reflectionHolantSetting

section Tensors

variable {Γ : Type} (i : Qbar) (hi : IsPrimitiveRoot i 4) (degree : Fin 3 → Γ)

local notation "L" => lettering i (fourthRoot_sq i hi) degree
local notation "s" => reflectionHolantSetting i

private theorem fold_tileEntry_value (word : List (Fin 3)) (state : Fin word.length → Fin 3) (u : Entry) :
    entryValue i ((word.foldl tileStep ((finFunctionFinEquiv state).val, u)).2) =
      entryValue i u * ((L).tile word.get).table state := by
  induction word generalizing u with
  | nil => simp [Lettering.tile]
  | cons a word ih =>
    rw [List.foldl_cons]
    change entryValue i ((word.foldl tileStep ((finFunctionFinEquiv state).val / 3,
      entryMul u (letterEntry a (radixDigit 3 (finFunctionFinEquiv state).val (0 : Fin (word.length + 1)).val)))).2) = _
    rw [radix_tail state, radixDigit_finFunctionFinEquiv state, ih, entryValue_mul i hi, letterEntry_value i hi]
    simp [Lettering.tile, lettering, Fin.prod_univ_succ, mul_assoc]

private theorem tileEntry_value (word : List (Fin 3)) (state : Fin word.length → Fin 3) :
    entryValue i (tileEntry word (finFunctionFinEquiv state).val) = ((L).tile word.get).table state := by
  simpa [tileEntry, entryValue] using fold_tileEntry_value i hi degree word state (some 0)

theorem tensor_tileCode (word : List (Fin 3)) (hne : word ≠ []) :
    (s).tensor (tileCode word) = (L).tile word.get := by
  cases word with
  | nil => exact (hne rfl).elim
  | cons a word =>
    apply congrArg (Signature.mk (word.length + 1))
    funext state
    change Fin (word.length + 1) → Fin 3 at state
    exact ((s).tensor_denseTensorCode_table (successorArity word.length) _ state).trans
      ((entryIndex_value i hi _).trans (tileEntry_value i hi degree (a :: word) state))

private theorem selectorIndex_of_state (x : Fin 8 → Fin 3) :
    selectorIndex (finFunctionFinEquiv x).val = Fourier.selectorEntry (m := 2) (n := 1) x := by
  unfold selectorIndex
  have hr : (⟨(finFunctionFinEquiv x).val % (3 ^ 8), by omega⟩ : Fin (3 ^ 8)) = finFunctionFinEquiv x :=
    Fin.ext (Nat.mod_eq_of_lt (finFunctionFinEquiv x).isLt)
  rw [hr, Equiv.symm_apply_apply]

theorem tensor_switchCode (word : List (Fin 3)) :
    (s).tensor (switchCode word) = Network.Caps.tiledSwitch L id word (Fourier.selector 2 1).table := by
  apply congrArg (Signature.mk (word.length + 8))
  funext state
  change (Fin (word.length + 8) → Fin 3) at state
  refine ((s).tensor_denseTensorCode_table (successorArity (word.length + 7)) (switchIndex word) state).trans ?_
  let front := state ∘ Fin.castAdd 8
  let rear := state ∘ Fin.natAdd word.length
  change (s).entries.getD (switchIndex word (@finFunctionFinEquiv 3 (word.length + 8) state).val) 0 =
    ((L).tile word.get).table front * (Fourier.selector 2 1).table rear
  have radix := radixIndex_add state
  have pos : 0 < 3 ^ word.length := Nat.pow_pos (by decide)
  have mod : (finFunctionFinEquiv state).val % (3 ^ word.length) = (finFunctionFinEquiv front).val := by
    rw [radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finFunctionFinEquiv front).isLt]
  have div : (finFunctionFinEquiv state).val / (3 ^ word.length) = (finFunctionFinEquiv rear).val := by
    rw [radix, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (finFunctionFinEquiv front).isLt, zero_add]
  rw [switchIndex, div, mod, selectorIndex_of_state]
  change _ = ((L).tile word.get).table front * (Fourier.selectorEntry (m := 2) (n := 1) rear : Qbar)
  unfold Fourier.selectorEntry
  split
  · rw [ite_eq_left rfl, entryIndex_value i hi, tileEntry_value i hi degree word front]
    simp
  · simp

end Tensors

variable {n m : ℕ}

/-- The oriented relator words from which the background tiles are made. -/
def relatorWords (P : FP n m) : List (List (Fin 3)) :=
  (List.ofFn (threeCappingString P)).flatMap fun word => [word, Network.Caps.inverseWord threeDual word]

theorem relatorWords_ne_nil (P : FP n m) {word : List (Fin 3)} (h : word ∈ relatorWords P) : word ≠ [] := by
  obtain ⟨u, hu, hword⟩ := List.mem_flatMap.mp h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
  simp at hword
  rcases hword with rfl | rfl
  · exact threeCappingString_ne_nil P j
  · simpa [Network.Caps.inverseWord] using threeCappingString_ne_nil P j

/-- The full background constraints include the reversals of the oriented relator tiles. -/
def backgroundWords (P : FP n m) : List (List (Fin 3)) :=
  relatorWords P ++ (relatorWords P).map List.reverse

theorem backgroundWords_ne_nil (P : FP n m) {word : List (Fin 3)} (h : word ∈ backgroundWords P) :
    word ≠ [] := by
  rcases List.mem_append.mp h with h | h
  · exact relatorWords_ne_nil P h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    simpa using relatorWords_ne_nil P hu

def background (P : FP n m) : SetCode := ((backgroundWords P).map tileCode, [])

def switch (w : Word n) : TensorCode := switchCode (threeTestString w)

def mirror (w : Word n) : TensorCode := TensorCode.reflect 3 (switch w)

theorem switch_computable (n : ℕ) : Computable (switch : Word n → TensorCode) :=
  switchCode_primrec.to_comp.comp ReflectedHNN.threeTestString_computable

theorem mirror_computable (n : ℕ) : Computable (mirror : Word n → TensorCode) :=
  (TensorCode.reflect_computable 3).comp (switch_computable n)

theorem switch_linear_arity (n : ℕ) : ∃ C D : ℕ, ∀ w : Word n, (switch w).1.val ≤ C * w.length + D := by
  obtain ⟨C, D, h⟩ := ReflectedHNN.threeTestString_linear_length n
  refine ⟨C, D + 8, fun w => ?_⟩
  change (threeTestString w).length + 8 ≤ _
  have hw := h w
  omega

noncomputable def family (i : Qbar) (P : FP n m) (w : Word n) : Palette Qbar 3 :=
  (reflectionHolantSetting i).reflectionFamily (background P) (switch w) (mirror w)

theorem background_left {Γ : Type} (i : Qbar) (hi : IsPrimitiveRoot i 4) (degree : Fin 3 → Γ)
    (P : FP n m) : ((reflectionHolantSetting i).palette (background P)).left =
      (backgroundWords P).map (fun word => (lettering i (fourthRoot_sq i hi) degree).tile word.get) := by
  change ((backgroundWords P).map tileCode).map (reflectionHolantSetting i).tensor = _
  rw [List.map_map]
  exact List.map_congr_left fun word hw => tensor_tileCode i hi degree word (backgroundWords_ne_nil P hw)

theorem family_right (i : Qbar) (P : FP n m) (w : Word n) : (family i P w).right = [equality Qbar 3 2] :=
  rfl

theorem family_finite (i : Qbar) (P : FP n m) (w : Word n) : (family i P w).equalities = false :=
  rfl

end Undec.Reflection.Three
