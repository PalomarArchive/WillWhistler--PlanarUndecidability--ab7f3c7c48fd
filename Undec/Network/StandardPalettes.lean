module

public import Undec.Network.StandardSwitch
public import Undec.Network.SettingPresentations
public import Undec.Group.HNN.ThreeInvolutionTestCode

/-! The fixed backgrounds and computable switches for the two standard letterings. -/

@[expose] public section

namespace Undec

open BooleanTensors StandardSwitch
open SmallPresentationStatements (FP Word)

set_option allowUnsafeReducibility true in
attribute [local reducible] bipartiteSetting holantSetting

private theorem ofFn_words_nonempty {q m : ℕ} (rows : Fin m → List (Fin q))
    (nonempty : ∀ i, rows i ≠ []) : ∀ w ∈ List.ofFn rows, w ≠ [] := by
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact nonempty i

private theorem reverseWords_nonempty {q : ℕ} {words : List (List (Fin q))}
    (nonempty : ∀ w ∈ words, w ≠ []) : ∀ w ∈ words.map List.reverse, w ≠ [] := by
  intro w hw
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hw
  simpa using nonempty row hr

namespace TwoValues

open Medial.RestrictedCables (junction selector)
open Network.BipartiteCaps (bitTile bitSwitch)

variable {n m : ℕ} (P : FP n m)

def backgroundWords : List (List (Fin 2)) := List.ofFn (TwoLetters.cappingString P)

theorem backgroundWords_nonempty : ∀ w ∈ backgroundWords P, w ≠ [] :=
  ofFn_words_nonempty _ (TwoLetters.cappingString_ne_nil P)

/-- The constraint relator tiles and their reversed structural tiles.
The cable junction is the first structural label. -/
def background : SetCode :=
  (wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P),
    code 2 4 junctionGate :: wordCodes 2 ((backgroundWords P).map List.reverse)
      (by exact reverseWords_nonempty (backgroundWords_nonempty P)))

def switch (w : Word n) : TensorCode := switchCode 2 11 selectorGateTwo (TwoLetters.testString w)

theorem switch_computable : Computable (switch : Word n → TensorCode) :=
  (switchCode_primrec 2 11 selectorGateTwo).to_comp.comp TwoLetters.testString_computable

def signature (K : Type) [Zero K] [One K] (w : Word n) : Signature K 2 :=
  bitSwitch (TwoLetters.testString w) (selector K).table

def palette (K : Type) [Zero K] [One K] (w : Word n) : Palette K 2 :=
  ⟨signature K w :: (backgroundWords P).map (bitTile K),
    junction K :: ((backgroundWords P).map List.reverse).map (bitTile K), false⟩

theorem cappingTiles_mem {K : Type} [Zero K] [One K] (w : Word n) (i : Fin (m + 1)) :
    bitTile K (TwoLetters.cappingString P i) ∈ (palette P K w).left ∧
      bitTile K (TwoLetters.cappingString P i).reverse ∈ (palette P K w).right := by
  have h : TwoLetters.cappingString P i ∈ backgroundWords P := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem h),
    List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem h))⟩

theorem tensor_wordGate (K : Type) [Zero K] [One K] (word : List (Fin 2)) :
    tensor K (wordGate word) = bitTile K word := by
  apply congrArg (Signature.mk word.length (K := K) (d := 2))
  funext x
  simp [wordGate]

theorem tensor_switchGate (K : Type) [Zero K] [One K] (w : Word n) :
    tensor K (switchGate (TwoLetters.testString w) selectorGateTwo) = signature K w := by
  have h := tensor_selectorGateTwo K
  apply congrArg (Signature.mk ((TwoLetters.testString w).length + 12) (K := K) (d := 2))
  funext x
  let tail : Fin 12 → Fin 2 := x ∘ Fin.natAdd (TwoLetters.testString w).length
  change (if switchGate (TwoLetters.testString w) selectorGateTwo x then 1 else 0) =
    if List.ofFn (x ∘ Fin.castAdd 12) = TwoLetters.testString w then (selector K).table tail else 0
  by_cases head : List.ofFn (x ∘ Fin.castAdd 12) = TwoLetters.testString w
  · have factor := congrFun (eq_of_heq (Signature.mk.inj h).2) tail
    simp only [switchGate, wordGate, decide_eq_true head, Bool.true_and, ite_eq_left head]
    exact factor
  · simp [switchGate, wordGate, head]

theorem family_eq (w : Word n) : bipartiteSetting.family (background P) (switch w) = palette P Qbar w := by
  let _ : NeZero bipartiteSetting.domain := ⟨by change 2 ≠ 0; decide⟩
  have bg := decode_wordCodes bipartiteSetting rfl (backgroundWords P) (backgroundWords_nonempty P)
  have rv := decode_wordCodes bipartiteSetting rfl ((backgroundWords P).map List.reverse)
    (reverseWords_nonempty (backgroundWords_nonempty P))
  have hl := (decode_switchCode bipartiteSetting rfl 11 selectorGateTwo (TwoLetters.testString w)).trans
    (tensor_switchGate Qbar w)
  change bipartiteSetting.tensor (switch w) = signature Qbar w at hl
  have hr := (decode_code bipartiteSetting rfl 4 junctionGate).trans (tensor_junctionGate Qbar)
  change (⟨bipartiteSetting.tensor (switch w) ::
    (wordCodes 2 (backgroundWords P) (backgroundWords_nonempty P)).map bipartiteSetting.tensor,
    bipartiteSetting.tensor (code 2 4 junctionGate) ::
      (wordCodes 2 ((backgroundWords P).map List.reverse) (reverseWords_nonempty (backgroundWords_nonempty P))).map
        bipartiteSetting.tensor, false⟩ : Palette Qbar 2) = _
  rw [hl, hr, bg, rv]
  simp [palette, tensor_wordGate]

end TwoValues

namespace ThreeValues

variable {n m : ℕ} (P : FP n m)

def relatorWords : List (List (Fin 3)) := List.ofFn (ThreeInvolutions.cappingString P)

theorem relatorWords_nonempty : ∀ w ∈ relatorWords P, w ≠ [] :=
  ofFn_words_nonempty _ (ThreeInvolutions.cappingString_ne_nil P)

/-- Both orientations of the relators are constraint tiles. -/
def backgroundWords : List (List (Fin 3)) := relatorWords P ++ (relatorWords P).map List.reverse

theorem backgroundWords_nonempty : ∀ w ∈ backgroundWords P, w ≠ [] := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact relatorWords_nonempty P w h
  · exact reverseWords_nonempty (relatorWords_nonempty P) w h

def background : SetCode := (wordCodes 3 (backgroundWords P) (backgroundWords_nonempty P), [])

def switch (w : Word n) : TensorCode := switchCode 3 5 (selectingGate 3) (ThreeInvolutions.testString w)

theorem switch_computable : Computable (switch : Word n → TensorCode) :=
  (switchCode_primrec 3 5 (selectingGate 3)).to_comp.comp ThreeInvolutions.testString_computable

def signature (K : Type) [Zero K] [One K] (w : Word n) : Signature K 3 :=
  tensor K (switchGate (ThreeInvolutions.testString w) (selectingGate 3))

def palette (K : Type) [Zero K] [One K] (w : Word n) : Palette K 3 :=
  binaryEqualityPalette (signature K w :: (backgroundWords P).map (fun word => tensor K (wordGate word)))

theorem family_eq (w : Word n) : holantSetting.family (background P) (switch w) = palette P Qbar w := by
  let _ : NeZero holantSetting.domain := ⟨by change 3 ≠ 0; decide⟩
  have bg := decode_wordCodes holantSetting rfl (backgroundWords P) (backgroundWords_nonempty P)
  have hs := decode_switchCode holantSetting rfl 5 (selectingGate 3) (ThreeInvolutions.testString w)
  change holantSetting.tensor (switch w) = signature Qbar w at hs
  change binaryEqualityPalette (holantSetting.tensor (switch w) ::
    (wordCodes 3 (backgroundWords P) (backgroundWords_nonempty P)).map holantSetting.tensor) = _
  rw [hs, bg]
  rfl

end ThreeValues

end Undec
