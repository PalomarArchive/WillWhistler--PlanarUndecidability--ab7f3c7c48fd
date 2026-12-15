module

public import Undec.Network.LoopSwitch
public import Undec.Network.StandardReadings
public import Undec.Network.FiniteIndexEasy
public import Undec.Network.SwitchArities
public import Undec.Network.FamilyAssembly
public import Undec.Medial.CableCap

/-! The two-value switch with the original eight-port cable loop. -/

@[expose] public section

namespace Undec.TwoValues

open SmallPresentationStatements (FP)
open Network.Caps (tiledSwitch)
open Network.BipartiteCaps (bitTile bitSwitch testString_realizes_with_hub)
open Network.LoopSwitch
open Medial.RestrictedCables (payload junction payload_natural payload_readsTrivially cable_cap_results)
open BooleanTensors TileAlgorithm

variable {n m : ℕ} (P : FP n m)

/-- The original cabled loop uses entry two at coincident smoothings. -/
noncomputable abbrev loopSetting : Setting := ⟨.bipartite, 2, [0, 1, 2]⟩

/-- Entry indices of the cabled payload are its natural-number entries. -/
def loopIndex (a : Fin 8 → Fin 2) : ℕ := (payload ℕ).table a

private theorem loopIndex_value (a : Fin 8 → Fin 2) :
    loopSetting.entries.getD (loopIndex a) 0 = (payload Qbar).table a := by
  have bound : loopIndex a ≤ 2 := by
    unfold loopIndex Medial.RestrictedCables.payload Medial.RestrictedCables.physicalTensor
    unfold Medial.RestrictedCables.logicalPayload Medial.loopTensor
    dsimp only
    split_ifs <;> decide
  have cases : loopIndex a = 0 ∨ loopIndex a = 1 ∨ loopIndex a = 2 := by omega
  rw [payload_natural]
  change _ = (loopIndex a : Qbar)
  rcases cases with eq | eq | eq <;> rw [eq] <;> norm_num [loopSetting]

/-- The literal positive test string followed by the original cable loop. -/
def loopSwitch (w : Word n) : TensorCode := indexedSwitchCode 2 7 loopIndex (TwoLetters.testString w)

theorem loopSwitch_computable : Computable (loopSwitch : Word n → TensorCode) := by
  unfold loopSwitch
  exact (indexedSwitchCode_primrec 2 7 loopIndex).to_comp.comp TwoLetters.testString_computable

noncomputable def loopSignature (w : Word n) : Signature Qbar 2 := bitSwitch (TwoLetters.testString w) (payload Qbar).table

noncomputable def loopPalette (w : Word n) : Palette Qbar 2 :=
  ⟨loopSignature w :: (backgroundWords P).map (bitTile Qbar), (palette P Qbar w).right, false⟩

theorem loopSwitch_tensor (w : Word n) : loopSetting.tensor (loopSwitch w) = loopSignature w := by
  rw [loopSwitch, decode_indexedSwitchCode]
  apply congrArg (Signature.mk ((TwoLetters.testString w).length + 8))
  funext x
  let front := x ∘ Fin.castAdd 8
  let rear := x ∘ Fin.natAdd (TwoLetters.testString w).length
  change (if List.ofFn front = TwoLetters.testString w then loopSetting.entries.getD (loopIndex rear) 0
      else loopSetting.entries.getD 0 0) =
    if List.ofFn front = TwoLetters.testString w then (payload Qbar).table rear else 0
  rw [loopIndex_value]
  rfl

theorem loop_family_eq (w : Word n) : loopSetting.family (background P) (loopSwitch w) = loopPalette P w := by
  have reversed (v : List (Fin 2)) (mem : v ∈ (backgroundWords P).map List.reverse) : v ≠ [] := by
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp mem
    exact fun nil => backgroundWords_nonempty P word hword (List.reverse_eq_nil_iff.mp nil)
  have bg := decode_wordCodes_of_entries loopSetting rfl rfl (backgroundWords P) (backgroundWords_nonempty P)
  have rev := decode_wordCodes_of_entries loopSetting rfl rfl ((backgroundWords P).map List.reverse) reversed
  have wire := (decode_code_of_entries loopSetting rfl rfl 4 StandardSwitch.junctionGate).trans
    (StandardSwitch.tensor_junctionGate Qbar)
  change (⟨loopSetting.tensor (loopSwitch w) ::
    (wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P)).map loopSetting.tensor,
    loopSetting.tensor (code 2 4 StandardSwitch.junctionGate) ::
      (wordCodes 2 ((backgroundWords P).map List.reverse) reversed).map loopSetting.tensor, false⟩ : Palette Qbar 2) = _
  rw [loopSwitch_tensor, bg, wire, rev]
  simp only [loopPalette, palette, tensor_wordGate]

variable (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem loop_easy (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    (loopPalette P w).Vanishes 0 ∧ (loopPalette P w).PolynomialTime ∧ (loopPalette P w).FiniteType := by
  let L := lettering P hn hi
  let f := HNN.homogeneousPairQuasimorphism (TwoLetters.associatedIso (TwoLetters.PresentationData P hn hi))
  have head : L.ConstraintReadsAtLeast f 3 (loopSignature w) := by
    rw [← loopSwitch_tensor]
    have exactSwitch := decode_standard_switch loopSetting (degree P hn hi) rfl 7 loopIndex
      (payload Qbar).table loopIndex_value (TwoLetters.testString w)
    change loopSetting.tensor (loopSwitch w) = _ at exactSwitch
    rw [exactSwitch]
    intro a support
    have read := tiledSwitch_reading L id (TwoLetters.testString w) (payload Qbar)
      (payload_readsTrivially (degree P hn hi) (stateDegree_square P hn hi)) a support
    change L.constraintReading a = ((TwoLetters.testString w).map (degree P hn hi)).prod at read
    change 3 ≤ f (L.constraintReading a)
    rw [read]
    exact ((TwoLetters.testString_capping P hn hi w).2 nontrivial).ge
  have inert : (loopPalette P w).Inert firstLabel :=
    inert_replaceFirst (readings P hn hi w nontrivial) head
      (HNN.homogeneousPairQuasimorphism_homogeneous _) (by norm_num [f])
  have left : (loopPalette P w).left = loopSignature w :: (backgroundWords P).map (fun v => L.tile v.get) := by
    exact congrArg (List.cons (loopSignature w))
      (List.map_congr_left fun v _ => (tensor_wordGate Qbar v).symm.trans (Lettering.standard_wordTile (degree P hn hi) v))
  have tiles := tiledOutside_firstLabel_palette (loopSignature w) (backgroundWords P) left
  exact ⟨inert.vanishes 0 rfl, (loopPalette P w).polynomialTime_of_inert_tiles L inert tiles,
    (loopPalette P w).finiteType_of_inert L inert tiles (L.tame_of_finite _ rfl)⟩

include hn hi in
theorem loop_hard (w : Word n) (trivial : P.wordProblem w) :
    ¬ (loopPalette P w).Vanishes 0 ∧ (loopPalette P w).SharpPHard ∧ ¬ (loopPalette P w).FiniteType := by
  let S := loopPalette P w
  let label : Fin S.left.length := ⟨0, Nat.succ_pos _⟩
  let wire : Fin S.right.length := ⟨0, Nat.succ_pos _⟩
  have tiles (i : Fin (m + 1)) : bitTile Qbar (TwoLetters.cappingString P i) ∈ S.left :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
  obtain ⟨c, width, valid, plane, appears, side, value⟩ := testString_realizes_with_hub P hn hi w trivial
    S rfl tiles (fun i => (cappingTiles_mem P w i).2) (payload Qbar).table label rfl
  have realizes : c.Realizes S (fun a => (1 : Qbar) * (payload Qbar).table a) :=
    ⟨width, valid, plane, fun d hd => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd; exact side i,
      fun x => (value x).trans (one_mul _).symm⟩
  obtain ⟨closed, left, _, nonzero, hard, infinite⟩ := cable_cap_results rfl wire rfl one_ne_zero realizes
  refine ⟨fun vanish => nonzero (vanish _ closed ?_), hard, infinite⟩
  obtain ⟨r, hr, labelEq⟩ := appears
  exact ⟨r, left.symm ▸ hr, labelEq⟩

/-- Theorem 8.5 with the original cabled payload, before introducing selector legs. -/
theorem original_loop_family :
    ∃ (n m : ℕ) (P : FP n m), Sigma01Complete P.wordProblem ∧
      IsSwitchFamily loopSetting (List.ofFn P.relator) (background P) (loopSwitch : Word n → TensorCode) ∧
      ∃ A B : ℕ, ∀ w : Word n, (loopSwitch w).1.val ≤ A * w.length + B := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  refine ⟨_, _, P, complete, ?_, ?_⟩
  · refine ⟨Sigma01Complete.not_computable (publicWordProblem_complete P complete), loopSwitch_computable, ?_, ?_⟩
    · intro w h
      rw [loop_family_eq]
      exact loop_easy P hn hi w (fun t => h ((wordProblem_iff_isTrivialWord P w).mp t))
    · intro w h
      rw [loop_family_eq]
      exact loop_hard P hn hi w ((wordProblem_iff_isTrivialWord P w).mpr h)
  · obtain ⟨A, B, bound⟩ := switch_arity_le _
    refine ⟨A, B, fun w => ?_⟩
    have old : (TwoLetters.testString w).length + 12 ≤ A * w.length + B := bound w
    change (TwoLetters.testString w).length + 8 ≤ _
    omega

end Undec.TwoValues
