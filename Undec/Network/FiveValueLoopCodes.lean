module

public import Undec.Network.LoopSwitch
public import Undec.Network.FiveValuePalette

/-! Dense codes for the Fourier switch with the original equality loop. -/

@[expose] public section

namespace Undec.FiveValues

open Network.Caps (tiledSwitch)
open Network.LoopSwitch (smoothingCount smoothingCount_value)
open Network.EqualitySelectorClosure (payload)

local instance : Primcodable (ZMod 2) := (inferInstance : Primcodable (Fin 2))
local instance : Primcodable (ZMod 3) := (inferInstance : Primcodable (Fin 3))

/-- The original loop can multiply a tile entry by two. The tile indices are retained. -/
noncomputable abbrev loopSetting (ω : Qbar) : Setting :=
  ⟨.csp, 5, (cspSetting ω).entries ++ [2, -2, 2 * ω, -2 * ω, 2 * ω ^ 2, -2 * ω ^ 2]⟩

private def loopEntryIndex (entry : Entry) (count : Fin 3) : ℕ :=
  match entry with
  | none => 0
  | some _ => if count = 0 then 0 else if count = 1 then entryIndex entry else 6 + entryIndex entry

private theorem loopEntryIndex_one (entry : Entry) : loopEntryIndex entry 1 = entryIndex entry := by
  cases entry <;> rfl

private theorem loopEntryIndex_value (ω : Qbar) (entry : Entry) (count : Fin 3) :
    (loopSetting ω).entries.getD (loopEntryIndex entry count) 0 = entryValue ω entry * (count.val : Qbar) := by
  rcases entry with _ | ⟨a, b⟩
  · simp [loopEntryIndex, entryValue, cspSetting]
  · fin_cases a <;> fin_cases b <;> fin_cases count <;>
      norm_num [loopSetting, cspSetting, loopEntryIndex, entryIndex, entryValue, ZMod.val] <;> ring

private def smoothingIndex (raw : ℕ) : Fin 3 :=
  smoothingCount (q := 5) (finFunctionFinEquiv.symm ⟨raw % (5 ^ 4), by omega⟩)

private theorem smoothingIndex_primrec : Primrec smoothingIndex :=
  (Primrec.dom_finite fun i : Fin (5 ^ 4) => smoothingCount (q := 5) (finFunctionFinEquiv.symm i)).comp
    (Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const _)))

private theorem smoothingIndex_value (a : Fin 4 → Fin 5) :
    smoothingIndex (finFunctionFinEquiv a).val = smoothingCount a := by
  unfold smoothingIndex
  rw [show (⟨(finFunctionFinEquiv a).val % (5 ^ 4), by omega⟩ : Fin (5 ^ 4)) = finFunctionFinEquiv a from
    Fin.ext (Nat.mod_eq_of_lt (finFunctionFinEquiv a).isLt), Equiv.symm_apply_apply]

private def loopSwitchIndex (word : List (Fin 3)) (raw : ℕ) : ℕ :=
  loopEntryIndex (tileEntry word (raw % (5 ^ word.length))) (smoothingIndex (raw / (5 ^ word.length)))

private theorem loopSwitchIndex_primrec : Primrec₂ loopSwitchIndex := by
  have base : Primrec fun p : List (Fin 3) × ℕ => 5 ^ p.1.length :=
    Primrec.nat_pow.comp (Primrec.const 5) (Primrec.list_length.comp Primrec.fst)
  have front := tileEntry_primrec.comp Primrec.fst (Primrec.nat_mod.comp Primrec.snd base)
  have rear := smoothingIndex_primrec.comp (Primrec.nat_div.comp Primrec.snd base)
  exact ((Primrec.dom_finite fun p : Entry × Fin 3 => loopEntryIndex p.1 p.2).comp (front.pair rear)).to₂

/-- The test-word tile followed by the four data ports of the equality loop. -/
@[no_expose]
def loopSwitchCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 5 (successorArity (word.length + 3)) (loopSwitchIndex word)

@[simp] theorem loopSwitchCode_arity (word : List (Fin 3)) : (loopSwitchCode word).1.val = word.length + 4 := by
  unfold loopSwitchCode
  rfl

theorem loopSwitchCode_primrec : Primrec loopSwitchCode :=
  denseTensorCode_primrec 5 (successorArity_primrec.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 3))) loopSwitchIndex_primrec

namespace Alphabet

variable {Γ : Type} [Group Γ] (A : Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

theorem tensor_tileCode_loopSetting (word : List (Fin 3)) (nonempty : word ≠ []) :
    (loopSetting ω).tensor (tileCode word) = A.wordTile ω hω word := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons a word =>
    apply congrArg (Signature.mk (word.length + 1))
    funext x
    change Fin (word.length + 1) → Fin 5 at x
    refine ((loopSetting ω).tensor_denseTensorCode_table (successorArity word.length) _ x).trans ?_
    change _ = (A.wordTile ω hω (a :: word)).table x
    let entry := tileEntry (a :: word) (finFunctionFinEquiv x).val
    calc
      _ = (loopSetting ω).entries.getD (loopEntryIndex entry 1) 0 :=
        congrArg (fun i => (loopSetting ω).entries.getD i 0) (loopEntryIndex_one entry).symm
      _ = entryValue ω entry * ((1 : Fin 3).val : Qbar) := loopEntryIndex_value ω entry 1
      _ = entryValue ω entry := by norm_num
      _ = _ := A.tileEntry_value ω hω (a :: word) x

theorem tensor_loopSwitchCode (word : List (Fin 3)) :
    (loopSetting ω).tensor (loopSwitchCode word) =
      tiledSwitch (A.lettering ω hω) activeLetter word (payload Qbar 5).table := by
  apply congrArg (Signature.mk (word.length + 4))
  funext x
  change Fin (word.length + 4) → Fin 5 at x
  refine ((loopSetting ω).tensor_denseTensorCode_table (successorArity (word.length + 3)) (loopSwitchIndex word) x).trans ?_
  let front := x ∘ Fin.castAdd 4
  let rear := x ∘ Fin.natAdd word.length
  change (loopSetting ω).entries.getD (loopSwitchIndex word (finFunctionFinEquiv x).val) 0 =
    (A.wordTile ω hω word).table front * (payload Qbar 5).table rear
  have split := radixIndex_add x
  have head : (finFunctionFinEquiv x).val % (5 ^ word.length) = (finFunctionFinEquiv front).val := by
    rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finFunctionFinEquiv front).isLt]
  have tail : (finFunctionFinEquiv x).val / (5 ^ word.length) = (finFunctionFinEquiv rear).val := by
    rw [split, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (finFunctionFinEquiv front).isLt, zero_add]
  rw [loopSwitchIndex, head, tail, smoothingIndex_value, loopEntryIndex_value,
    A.tileEntry_value ω hω, smoothingCount_value]

end Alphabet

end Undec.FiveValues
