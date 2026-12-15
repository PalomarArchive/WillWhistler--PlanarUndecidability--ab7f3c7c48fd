module

public import Undec.Network.Reflection.FivePalettes
public import Undec.Network.Reflection.FiveHard
public import Undec.Network.Reflection.FiveValueGroupCaps

/-! Realizing the five-value selector in the reflected palette on a trivial input word. -/

@[expose] public section

namespace Undec.Reflection

open SmallPresentationStatements (FP Word)
open Network.Caps (inverseWord)
open Undec.FiveValues.Reflection (alphabet cappingString cappingString_ne_nil testString testString_picture)

/-- The reflected palette admits a marked selector cap on every trivial source word. -/
theorem cspSelectorCap {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
    (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
    (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (w : Word n) (hw : P.wordProblem w) :
    Undec.FiveValues.HasMarkedSelectorCap
      (FiveValues.family ω (List.ofFn (cappingString P hn hi)) (testString P hn hi w)) := by
  let caps := List.ofFn (cappingString P hn hi)
  let word := testString P hn hi w
  let A := alphabet P hn hi
  let p := FiveValues.family ω caps word
  have nonempty (v : List (Fin 3)) (hv : v ∈ caps) : v ≠ [] := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact cappingString_ne_nil P hn hi i
  have left := FiveValues.family_left A ω hω caps nonempty word
  obtain ⟨picture⟩ := testString_picture P hn hi w hw
  refine A.selector_binary_of_picture ω hω picture p rfl rfl ?_ ?_
  · rw [left]
    rfl
  · intro row hr
    have oriented : row.map picture.letter ∈ FiveValues.orientedWords caps := by
      rcases picture.internal_words row hr with h | h
      · obtain ⟨i, he⟩ := h
        exact List.mem_flatMap.mpr ⟨cappingString P hn hi i, List.mem_ofFn.mpr ⟨i, rfl⟩,
          by simp [← he]⟩
      · obtain ⟨v, ⟨i, rfl⟩, he⟩ := h
        exact List.mem_flatMap.mpr ⟨cappingString P hn hi i, List.mem_ofFn.mpr ⟨i, rfl⟩,
          by simp [← he, inverseWord, Undec.FiveValues.inverseString]⟩
    change A.wordTile ω hω (row.map picture.letter) ∈ p.left
    rw [left]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
      (List.mem_append_left _ oriented)))

end Undec.Reflection
