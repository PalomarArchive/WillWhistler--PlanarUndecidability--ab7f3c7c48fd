module

public import Undec.Network.IntegerFiveTiles
public import Undec.Network.Reflection.FiveValueGroupCaps
public import Undec.Recognition.FromFamily

/-! The odd relator words of the integer-entry family. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (subst eval power gen)
open Undec.FiveValues
open Undec.Network.Caps

def cubicWord : List (Fin 3) := [1, 1, 1]

/-- Count the letters belonging to the three-value block. -/
def cycleCount (word : List (Fin 3)) : ℕ := word.countP (· != 0)

def OddWord (word : List (Fin 3)) : Prop := Odd (cycleCount word)

instance (word : List (Fin 3)) : Decidable (OddWord word) := inferInstanceAs (Decidable (Odd (cycleCount word)))

@[simp] theorem cycleCount_append (a b : List (Fin 3)) : cycleCount (a ++ b) = cycleCount a + cycleCount b :=
  List.countP_append

@[simp] theorem cycleCount_cubicWord : cycleCount cubicWord = 3 := by decide

theorem oddWord_active {word : List (Fin 3)} (odd : OddWord word) : ∃ i : Fin word.length, word.get i ≠ 0 := by
  have pos : 0 < cycleCount word := by
    obtain ⟨k, h⟩ := odd
    omega
  obtain ⟨j, mem, active⟩ := List.countP_pos_iff.mp pos
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨i, by simpa using active⟩

theorem oddWord_ne_nil {word : List (Fin 3)} (odd : OddWord word) : word ≠ [] := by
  obtain ⟨i, _⟩ := oddWord_active odd
  exact List.ne_nil_of_mem (List.get_mem _ i)

theorem cycleCount_inverseString (w : List (Fin 3)) : cycleCount (inverseString w) = cycleCount w := by
  have same : (fun i : Fin 3 => dualIndex i != 0) = (· != 0) := by funext i; fin_cases i <;> decide
  simp only [cycleCount, inverseString, List.countP_map, Function.comp_def, same, List.countP_reverse]

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

noncomputable section

def liftedRelator (j : Fin m) : List (Fin 3) :=
  (subst (Reflection.liftCode P hn hi) (P.relator j)).map alphabetIndex

/-- Pad the base relators with the identity-reading cubic exactly when needed. -/
def paddedRelator (j : Fin m) : List (Fin 3) :=
  let w := liftedRelator P hn hi j
  if OddWord w then w else w ++ cubicWord

def relatorWords : List (List (Fin 3)) := cubicWord :: List.ofFn (paddedRelator P hn hi)

def backgroundWords : List (List (Fin 3)) :=
  relatorWords P hn hi ++ (relatorWords P hn hi).map inverseString

private theorem odd_paddedRelator (j : Fin m) : OddWord (paddedRelator P hn hi j) := by
  dsimp [paddedRelator]
  split_ifs with odd
  · exact odd
  · unfold OddWord at odd ⊢
    rw [cycleCount_append, cycleCount_cubicWord]
    exact (Nat.not_odd_iff_even.mp odd).add_odd (by decide)

theorem odd_relatorWord {word : List (Fin 3)} (mem : word ∈ relatorWords P hn hi) : OddWord word := by
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact odd_paddedRelator P hn hi j

theorem odd_backgroundWord {word : List (Fin 3)} (mem : word ∈ backgroundWords P hn hi) : OddWord word := by
  rcases List.mem_append.mp mem with mem | mem
  · exact odd_relatorWord P hn hi mem
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    change Odd (cycleCount (inverseString r))
    rw [cycleCount_inverseString]
    exact odd_relatorWord P hn hi hr

private theorem cycleCount_of_power (word : List (Fin 3)) (k : ℕ) :
    cycleCount ((List.replicate k word).flatten) = k * cycleCount word := by
  induction k with
  | zero => simp [cycleCount]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, cycleCount_append, ih, Nat.succ_mul, Nat.add_comm]

theorem odd_testString (w : Word n) : OddWord (Reflection.testString P hn hi w) := by
  let v := (Reflection.windowCode P hn hi w).map alphabetIndex
  have words : Reflection.testString P hn hi w = (List.replicate 100 v).flatten ++ cubicWord := by
    simp only [Reflection.testString, Reflection.testCode, power, v, List.map_append, List.map_flatten,
      List.map_replicate]
    rfl
  change Odd (cycleCount _)
  rw [words, cycleCount_append, cycleCount_of_power, cycleCount_cubicWord]
  exact ⟨50 * cycleCount v + 1, by omega⟩

def background : SetCode := ((backgroundWords P hn hi).map tileCode, [])

def switch (w : Word n) : TensorCode := tileCode (Reflection.testString P hn hi w)

def family (w : Word n) : Palette Qbar 5 := setting.family (background P hn hi) (switch P hn hi w)

theorem switch_computable : Computable (switch P hn hi) :=
  tileCode_primrec.to_comp.comp (Reflection.testString_computable P hn hi)

theorem familyCode_computable : Computable (fun w : Word n => Setting.familyCode (background P hn hi) (switch P hn hi w)) := by
  exact ((Computable.list_cons.comp (switch_computable P hn hi) (Computable.const (background P hn hi).1)).pair
    (Computable.const (background P hn hi).2))

theorem switch_arity (w : Word n) : (switch P hn hi w).1.val = (Reflection.testString P hn hi w).length := by
  change (Reflection.testString P hn hi w).length - 1 + 1 = _
  have positive := List.length_pos_of_ne_nil (Reflection.testString_ne_nil P hn hi w)
  omega

theorem switch_arity_linear : ∃ a b : ℕ, ∀ w : Word n, (switch P hn hi w).1.val ≤ a * w.length + b := by
  simpa only [switch_arity] using Reflection.testString_length_le P hn hi

theorem family_left (w : Word n) : (family P hn hi w).left =
    realTile (Reflection.testString P hn hi w) :: (backgroundWords P hn hi).map realTile := by
  change (setting.tensor (tileCode (Reflection.testString P hn hi w))) ::
    ((backgroundWords P hn hi).map tileCode).map setting.tensor = _
  rw [tensor_tileCode _ (Reflection.testString_ne_nil P hn hi w), List.map_map]
  congr 1
  exact List.map_congr_left fun word mem => tensor_tileCode _ (oddWord_ne_nil (odd_backgroundWord P hn hi mem))

theorem family_entries (w : Word n) (S : Signature Qbar 5) (member : S ∈ (family P hn hi w).left)
    (x : Fin S.arity → Fin 5) : S.table x ∈ ({0, 1, -1} : Set Qbar) := by
  rw [family_left] at member
  obtain ⟨word, rfl⟩ : ∃ word, realTile word = S := by
    rcases List.mem_cons.mp member with h | h
    · exact ⟨_, h.symm⟩
    · obtain ⟨w, _, hw⟩ := List.mem_map.mp h
      exact ⟨w, hw⟩
  change Fin word.length → Fin 5 at x
  change (signedEntry (tileEntry word (finFunctionFinEquiv x).val) : Qbar) ∈ _
  have entries := signedEntry_mem (tileEntry word (finFunctionFinEquiv x).val)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at entries
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases entries with zero | one | neg
  · exact Or.inl (by exact_mod_cast zero)
  · exact Or.inr (Or.inl (by exact_mod_cast one))
  · exact Or.inr (Or.inr (by exact_mod_cast neg))

theorem switch_nonzero (ω : Qbar) (primitive : IsPrimitiveRoot ω 3) (w : Word n) :
    (setting.tensor (switch P hn hi w)).table ≠ 0 := by
  rw [switch, tensor_tileCode _ (Reflection.testString_ne_nil P hn hi w)]
  exact realTile_nonzero (Reflection.alphabet P hn hi) ω primitive (oddWord_active (odd_testString P hn hi w))

theorem family_presentation (w : Word n) : (presentation (Setting.familyCode (background P hn hi)
    (switch P hn hi w))).denotation = family P hn hi w := presentation_denotation _

theorem family_cubic (w : Word n) :
    let Q := presentation (Setting.familyCode (background P hn hi) (switch P hn hi w))
    ∃ j : Fin Q.palette.left.length, Q.palette.left.get j = cubicTensor Q.K := by
  let Q := presentation (Setting.familyCode (background P hn hi) (switch P hn hi w))
  have size : 1 < Q.palette.left.length := by
    simp [Q, presentation, Presentation.rational, Setting.paletteWithEntries, Setting.familyCode,
      allEqualitiesPalette, background, backgroundWords, relatorWords]
  refine ⟨⟨1, size⟩, Signature.map_injective Q.intoQbar.injective ?_⟩
  have h := congrArg (fun p : Palette Qbar 5 => p.left[1]?) (family_presentation P hn hi w)
  rw [family_left P hn hi w] at h
  change (Q.palette.left.map (Signature.map Q.intoQbar))[1]? =
    (realTile _ :: (backgroundWords P hn hi).map realTile)[1]? at h
  have mapped : (Q.palette.left.get ⟨1, size⟩).map Q.intoQbar = cubicTensor Qbar := by
    simpa [List.getElem?_eq_getElem size, backgroundWords, relatorWords, cubicWord, realTile_cubic] using h
  rw [mapped]
  apply congrArg (Signature.mk 3)
  funext x
  exact (map_intCast Q.intoQbar (cubicEntry x)).symm

end

end Undec.IntegerFiveValues
