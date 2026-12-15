module

public import Undec.Network.Reflection.Code
public import Undec.Network.Reflection.TwoPositive
public import Undec.Group.HNN.ReflectedTestCode
public import Undec.Network.StandardPalettes

/-! Reflected binary tiles, the cable junction, and the two-value coded family. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

open BooleanTensors StandardSwitch
open Network.BipartiteCaps (bitTile bitSwitch)
open Medial.RestrictedCables (selector junction)
open SmallPresentationStatements (FP Word)
open Undec.Core.Holant.Complexity.Structured (reverseOfFnRev)

set_option allowUnsafeReducibility true in
attribute [local reducible] bipartiteSetting

variable {n m : ℕ} (P : FP n m)

/-- The positive spelling of the symmetric pair-count test. -/
def testString (w : Word n) : List (Fin 2) := TwoLetters.positiveCode (ReflectedHNN.testCode w)

theorem testString_computable : Computable (testString : Word n → List (Fin 2)) :=
  (TwoLetters.positiveCode_primrec.comp ReflectedHNN.testCode_primrec).to_comp

def relatorWords : List (List (Fin 2)) := List.ofFn (positiveRows (ReflectedHNN.presentation P))

def backgroundWords : List (List (Fin 2)) := relatorWords P ++ (relatorWords P).map List.reverse

theorem backgroundWords_nonempty : ∀ word ∈ backgroundWords P, word ≠ [] := by
  have original (word : List (Fin 2)) (mem : word ∈ relatorWords P) : word ≠ [] := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact positiveRows_ne_nil _ i
  intro word mem
  rcases List.mem_append.mp mem with h | h
  · exact original word h
  · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
    simpa using original row hr

theorem reverse_mem_backgroundWords (word : List (Fin 2)) (h : word ∈ backgroundWords P) :
    word.reverse ∈ backgroundWords P := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))
  · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
    rw [List.reverse_reverse]
    exact List.mem_append.mpr (Or.inl hr)

/-- Each relator and its reverse occurs on both sides. The junction is the first structural label. -/
def background : SetCode :=
  let words := wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P)
  (words, code 2 4 junctionGate :: words)

def switch (w : Word n) : TensorCode := switchCode 2 11 selectorGateTwo (testString w)

def mirror (w : Word n) : TensorCode := TensorCode.reflect 2 (switch w)

theorem switch_computable : Computable (switch : Word n → TensorCode) :=
  (switchCode_primrec 2 11 selectorGateTwo).to_comp.comp testString_computable

theorem mirror_computable : Computable (mirror : Word n → TensorCode) :=
  (TensorCode.reflect_computable 2).comp switch_computable

theorem switch_arity_le : ∃ C D : ℕ, ∀ w : Word n, (switch w).1.val ≤ C * w.length + D := by
  obtain ⟨C, D, bound⟩ := ReflectedHNN.testCode_linear_length n
  refine ⟨3 * C, 3 * D + 12, fun w => ?_⟩
  have h := (TwoLetters.positiveCode_length_le (ReflectedHNN.testCode w)).trans
    (Nat.mul_le_mul_left 3 (bound w))
  change (testString w).length + 12 ≤ 3 * C * w.length + (3 * D + 12)
  simpa only [testString, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using Nat.add_le_add_right h 12

def signature (K : Type) [Zero K] [One K] (w : Word n) : Signature K 2 :=
  tensor K (switchGate (testString w) selectorGateTwo)

theorem signature_eq_bitSwitch (K : Type) [Zero K] [One K] (w : Word n) :
    signature K w = bitSwitch (testString w) (selector K).table := by
  have h := tensor_selectorGateTwo K
  apply congrArg (Signature.mk ((testString w).length + 12) (K := K) (d := 2))
  funext x
  let tail : Fin 12 → Fin 2 := x ∘ Fin.natAdd (testString w).length
  change (if switchGate (testString w) selectorGateTwo x then 1 else 0) =
    if List.ofFn (x ∘ Fin.castAdd 12) = testString w then (selector K).table tail else 0
  by_cases head : List.ofFn (x ∘ Fin.castAdd 12) = testString w
  · have factor := congrFun (eq_of_heq (Signature.mk.inj h).2) tail
    simp only [switchGate, wordGate, decide_eq_true head, Bool.true_and, ite_eq_left head]
    exact factor
  · simp [switchGate, wordGate, head]

def palette (K : Type) [Zero K] [One K] (w : Word n) : Palette K 2 :=
  let tiles := (backgroundWords P).map (bitTile K)
  ⟨signature K w :: (signature K w).reflect :: tiles, junction K :: tiles, false⟩

theorem cappingTiles_mem {K : Type} [Zero K] [One K] (w : Word n)
    (i : Fin (m + m + 1 + 1)) :
    let row := positiveRows (ReflectedHNN.presentation P) i
    bitTile K row ∈ (palette P K w).left ∧ bitTile K row.reverse ∈ (palette P K w).right := by
  let row := positiveRows (ReflectedHNN.presentation P) i
  have h : row ∈ backgroundWords P := List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))
  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)),
    List.mem_cons_of_mem _ (List.mem_map_of_mem (reverse_mem_backgroundWords P row h))⟩

noncomputable def family (w : Word n) : Palette Qbar 2 :=
  bipartiteSetting.reflectionFamily (background P) (switch w) (mirror w)

theorem family_eq (w : Word n) : family P w = palette P Qbar w := by
  let _ : NeZero bipartiteSetting.domain := ⟨by change 2 ≠ 0; decide⟩
  have hb := decode_wordCodes bipartiteSetting rfl (backgroundWords P) (backgroundWords_nonempty P)
  have hs := decode_switchCode bipartiteSetting rfl 11 selectorGateTwo (testString w)
  change bipartiteSetting.tensor (switch w) = signature Qbar w at hs
  have hm : bipartiteSetting.tensor (mirror w) = (signature Qbar w).reflect := by
    rw [show mirror w = TensorCode.reflect bipartiteSetting.domain (switch w) from rfl,
      Setting.tensor_reflect, hs]
  have hj := (decode_code bipartiteSetting rfl 4 junctionGate).trans (tensor_junctionGate Qbar)
  let tiles := wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P)
  change (⟨bipartiteSetting.tensor (switch w) :: bipartiteSetting.tensor (mirror w) ::
    tiles.map bipartiteSetting.tensor, bipartiteSetting.tensor (code 2 4 junctionGate) ::
    tiles.map bipartiteSetting.tensor, false⟩ : Palette Qbar 2) = _
  dsimp only [tiles]
  rw [hs, hm, hj, hb]
  simp only [palette, Undec.TwoValues.tensor_wordGate]

/-- The exact rational presentation of the reflected binary family. -/
noncomputable def workingPresentation (w : Word n) : Presentation 2 :=
  Presentation.rational (palette P ℚ w)

@[simp] theorem workingPresentation_denotation (w : Word n) :
    (workingPresentation P w).denotation = palette P Qbar w := by
  let f : ℚ →+* Qbar := algebraMap ℚ Qbar
  have tiles (word : List (Fin 2)) : (bitTile ℚ word).map f = bitTile Qbar word := by
    rw [← Undec.TwoValues.tensor_wordGate, map_tensor, Undec.TwoValues.tensor_wordGate]
  have hs : (signature ℚ w).map f = signature Qbar w := map_tensor f _
  have hm : (signature ℚ w).reflect.map f = (signature Qbar w).reflect := by
    rw [← Signature.reflect_map, hs]
  have hj : (junction ℚ).map f = junction Qbar := by
    rw [← tensor_junctionGate, map_tensor, tensor_junctionGate]
  change (palette P ℚ w).map f = _
  simp only [palette, Palette.map, List.map_cons, hs, hm, hj, List.map_map, Function.comp_def, tiles]

private theorem signature_eq_of_cast {K : Type} {q : ℕ} {S T : Signature K q}
    (arity : S.arity = T.arity)
    (same : ∀ a, S.table a = T.table (a ∘ Fin.cast arity.symm)) : S = T := by
  cases S with
  | mk s tableS =>
    cases T with
    | mk t tableT =>
      dsimp only at arity
      subst t
      exact congrArg (Signature.mk s) (funext same)

private theorem ofFn_cast {α : Type*} {k l : ℕ} (h : k = l) (a : Fin l → α) :
    List.ofFn (a ∘ Fin.cast h) = List.ofFn a := by
  subst l
  rfl

theorem bitTile_reflect (K : Type) [Zero K] [One K] (word : List (Fin 2)) :
    (bitTile K word).reflect = bitTile K word.reverse := by
  apply signature_eq_of_cast (List.length_reverse (as := word)).symm
  intro a
  change Fin word.length → Fin 2 at a
  change (if List.ofFn (a ∘ Fin.rev) = word then 1 else 0) =
    (if List.ofFn (a ∘ Fin.cast (List.length_reverse (as := word))) = word.reverse then 1 else 0)
  have rev : (List.ofFn a).reverse = word ↔ List.ofFn a = word.reverse :=
    ⟨fun h => by simpa using congrArg List.reverse h,
      fun h => by simpa using congrArg List.reverse h⟩
  have enum : (List.ofFn a).reverse = List.ofFn (a ∘ Fin.rev) := reverseOfFnRev a
  simp only [ofFn_cast, ← enum, rev]

private theorem junctionGate_reverse :
    ∀ a : Fin 4 → Fin 2, junctionGate (a ∘ Fin.rev) = junctionGate a := by decide

/-- The reflected cable junction is the same tensor. -/
theorem junction_reflect (K : Type) [Zero K] [One K] : (junction K).reflect = junction K := by
  rw [← tensor_junctionGate]
  apply congrArg (Signature.mk 4 (K := K) (d := 2))
  funext x
  exact congrArg (fun b : Bool => if b then (1 : K) else 0) (junctionGate_reverse x)

theorem background_closed : (bipartiteSetting.palette (background P)).ReflectionClosed := by
  let _ : NeZero bipartiteSetting.domain := ⟨by change 2 ≠ 0; decide⟩
  let codes := wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P)
  have hb := decode_wordCodes bipartiteSetting rfl (backgroundWords P) (backgroundWords_nonempty P)
  have hj := (decode_code bipartiteSetting rfl 4 junctionGate).trans (tensor_junctionGate Qbar)
  change (⟨codes.map bipartiteSetting.tensor, bipartiteSetting.tensor (code 2 4 junctionGate) ::
    codes.map bipartiteSetting.tensor, false⟩ : Palette Qbar 2).ReflectionClosed
  dsimp only [codes]
  rw [hb, hj]
  simp only [Undec.TwoValues.tensor_wordGate]
  have tiles (t : Signature Qbar 2) (ht : t ∈ (backgroundWords P).map (bitTile Qbar)) :
      t.reflect ∈ (backgroundWords P).map (bitTile Qbar) := by
    obtain ⟨word, hw, rfl⟩ := List.mem_map.mp ht
    rw [bitTile_reflect]
    exact List.mem_map_of_mem (reverse_mem_backgroundWords P word hw)
  constructor
  · exact tiles
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons.mpr (Or.inl (junction_reflect Qbar))
    · exact List.mem_cons_of_mem _ (tiles t ht)

theorem family_closed (w : Word n) : (family P w).ReflectionClosed :=
  bipartiteSetting.reflectionFamily_closed _ _ _ (background_closed P)
    (bipartiteSetting.tensor_reflect (switch w))

end Undec.Reflection.TwoValues
