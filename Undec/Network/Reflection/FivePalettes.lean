module

public import Undec.Network.FiveValuePalette
public import Undec.Network.Reflection.Letters

/-! Dense codes and Fourier tiles for the reflection-closed five-value palette. -/

@[expose] public section

namespace Undec.Reflection.FiveValues

open Undec.FiveValues (activeLetter inverseString switchCode tileCode)

/-- The two orientations of each word used as a capping relator. -/
def orientedWords (caps : List (List (Fin 3))) : List (List (Fin 3)) :=
  caps.flatMap fun word => [word, inverseString word]

/-- The background also contains the reversal of each oriented capping word. -/
def backgroundWords (caps : List (List (Fin 3))) : List (List (Fin 3)) :=
  orientedWords caps ++ (orientedWords caps).map List.reverse

theorem orientedWords_ne_nil {caps : List (List (Fin 3))} (nonempty : ∀ word ∈ caps, word ≠ [])
    {word : List (Fin 3)} (h : word ∈ orientedWords caps) : word ≠ [] := by
  obtain ⟨cap, hcap, orientations⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at orientations
  rcases orientations with rfl | rfl
  · exact nonempty _ hcap
  · simpa [inverseString] using nonempty cap hcap

theorem backgroundWords_ne_nil {caps : List (List (Fin 3))} (nonempty : ∀ word ∈ caps, word ≠ [])
    {word : List (Fin 3)} (h : word ∈ backgroundWords caps) : word ≠ [] := by
  rcases List.mem_append.mp h with h | h
  · exact orientedWords_ne_nil nonempty h
  · obtain ⟨cap, hcap, rfl⟩ := List.mem_map.mp h
    simpa using orientedWords_ne_nil nonempty hcap

/-- The fixed constraint codes and the implicit positive-arity equalities. -/
def background (caps : List (List (Fin 3))) : SetCode := ((backgroundWords caps).map tileCode, [])

abbrev switch : List (Fin 3) → TensorCode := switchCode

def mirror (word : List (Fin 3)) : TensorCode := TensorCode.reflect 5 (switch word)

theorem switch_computable : Computable switch := Undec.FiveValues.switchCode_primrec.to_comp

theorem mirror_computable : Computable mirror := (TensorCode.reflect_computable 5).comp switch_computable

theorem switch_arity (word : List (Fin 3)) : (switch word).1.val = word.length + 8 := rfl

/-- The switch and mirror occupy the first two labels, above the fixed background. -/
noncomputable def family (ω : Qbar) (caps : List (List (Fin 3))) (word : List (Fin 3)) : Palette Qbar 5 :=
  (cspSetting ω).reflectionFamily (background caps) (switch word) (mirror word)

theorem family_right (ω : Qbar) (caps : List (List (Fin 3))) (word : List (Fin 3)) :
    (family ω caps word).right = [] := rfl

theorem family_equalities (ω : Qbar) (caps : List (List (Fin 3))) (word : List (Fin 3)) :
    (family ω caps word).equalities = true := rfl

/-- Interpret the same dense codes in the exact cubic-root field. -/
noncomputable def familyPresentation (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
    (caps : List (List (Fin 3))) (word : List (Fin 3)) : Presentation 5 :=
  cspPresentation ω hω (reflectionFamilyCode (background caps) (switch word) (mirror word))

theorem familyPresentation_denotation (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
    (caps : List (List (Fin 3))) (word : List (Fin 3)) :
    (familyPresentation ω hω caps word).denotation = family ω caps word :=
  cspPresentation_denotation ω hω _

theorem mirror_eq (ω : Qbar) (word : List (Fin 3)) :
    (cspSetting ω).tensor (mirror word) = ((cspSetting ω).tensor (switch word)).reflect :=
  (cspSetting ω).tensor_reflect (switch word)

variable {Γ : Type} [Group Γ] (A : Undec.FiveValues.Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
  (caps : List (List (Fin 3))) (nonempty : ∀ word ∈ caps, word ≠ [])

include nonempty in
theorem background_left : ((cspSetting ω).palette (background caps)).left =
    (backgroundWords caps).map (A.wordTile ω hω) := by
  change ((backgroundWords caps).map tileCode).map (cspSetting ω).tensor = _
  rw [List.map_map]
  exact List.map_congr_left fun word h => A.tensor_tileCode ω hω word (backgroundWords_ne_nil nonempty h)

include nonempty in
theorem family_left (word : List (Fin 3)) : (family ω caps word).left =
    A.tileSelector ω hω word :: (A.tileSelector ω hω word).reflect ::
      (backgroundWords caps).map (A.wordTile ω hω) := by
  unfold family
  rw [Setting.reflectionFamily_left, mirror_eq, A.tensor_switchCode ω hω,
    background_left A ω hω caps nonempty]
  rfl

private theorem reverse_mem_backgroundWords {word : List (Fin 3)} (h : word ∈ backgroundWords caps) :
    word.reverse ∈ backgroundWords caps := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (by simpa using hu)

include A hω nonempty in
theorem background_closed : ((cspSetting ω).palette (background caps)).ReflectionClosed := by
  constructor
  · rw [background_left A ω hω caps nonempty]
    intro t ht
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp ht
    change (A.wordTile ω hω word).reflect ∈ (backgroundWords caps).map (A.wordTile ω hω)
    have reflected : (A.wordTile ω hω word).reflect = A.wordTile ω hω word.reverse :=
      (A.lettering ω hω).wordTile_reflect activeLetter word
    rw [reflected]
    exact List.mem_map_of_mem (reverse_mem_backgroundWords caps hword)
  · intro t ht
    nomatch (show t ∈ ([] : List (Signature Qbar 5)) from ht)

include A hω nonempty in
theorem family_closed (word : List (Fin 3)) : (family ω caps word).ReflectionClosed :=
  (cspSetting ω).reflectionFamily_closed _ _ _ (background_closed A ω hω caps nonempty) (mirror_eq ω word)

/-- The tile words indexed in the full five-letter Fourier basis. -/
def tileWords (caps : List (List (Fin 3))) : List (List (Fin 5)) :=
  (backgroundWords caps).map (List.map activeLetter)

include nonempty in
theorem family_left_tiles (word : List (Fin 3)) : (family ω caps word).left =
    A.tileSelector ω hω word :: (A.tileSelector ω hω word).reflect ::
      (tileWords caps).map (fun w => (A.lettering ω hω).tile w.get) := by
  rw [family_left A ω hω caps nonempty]
  apply congrArg (fun ts => A.tileSelector ω hω word :: (A.tileSelector ω hω word).reflect :: ts)
  unfold tileWords
  rw [List.map_map]
  refine List.map_congr_left fun w _ => ?_
  exact (A.lettering ω hω).tile_congr_length (List.length_map _).symm _ _ fun j => by
    simp [List.get_eq_getElem]

end Undec.Reflection.FiveValues
