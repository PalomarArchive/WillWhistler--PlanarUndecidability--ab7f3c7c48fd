module

public import Undec.Network.FiveValuePalette
public import Undec.Network.PresentedCaps
public import Undec.Network.BinaryWireCaps

/-! Pictures and binary-equality capping for the five-value selector. -/

@[expose] public section

namespace Undec.FiveValues

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (eval subst)
open Network.Caps

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

local notation "L" => cspLettering P hn hi ω hω
local notation "Family" => Setting.family (cspSetting ω) (background P hn hi)

private theorem dualIndex_involutive : Function.Involutive dualIndex := by
  intro i
  fin_cases i <;> decide

private theorem interpret_active_alphabet (word : SmallPresentationStatements.Word 2) :
    interpretWord Fin.castSucc dualIndex word = word.map alphabetIndex := by
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  fin_cases i <;> cases b <;> decide

/-- A trivial input gives a numbered cap with the background tiles as internal vertices. -/
theorem testString_picture (w : Word n) (hw : P.wordProblem w) :
    Nonempty (NumberedPicture dualIndex (orientedRelators dualIndex (Set.range (cappingString P hn hi)))
      (testString P hn hi w)) := by
  let rels := Set.range (cappingString P hn hi)
  have cycle : wordValue dualIndex rels [1, 1, 1] = 1 :=
    wordValue_eq_one_of_rel _ _ ⟨(0 : Fin (m + 1)), rfl⟩
  have holds (i : Fin (m + 2)) :
      wordValue dualIndex rels (interpretWord Fin.castSucc dualIndex ((presentation P hn hi).relator i)) = 1 := by
    rw [interpret_active_alphabet]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
    · exact wordValue_duality dualIndex rels 0
    · exact cycle
    · intro j
      let u := (subst (liftCode P hn hi) (P.relator j)).map alphabetIndex
      have hu : wordValue dualIndex rels (u ++ [1, 1, 1]) = 1 :=
        wordValue_eq_one_of_rel _ _ ⟨j.succ, rfl⟩
      rw [wordValue_append, cycle, mul_one] at hu
      exact hu
  apply numbered_picture_of_trivial dualIndex dualIndex_involutive
  have ht := (testRead_eq P hn hi w).symm.trans ((testString_capping P hn hi w).1 hw)
  have hp := wordValue_of_presentation (presentation P hn hi) Fin.castSucc dualIndex rels holds
    (testCode P hn hi w) ht
  simpa only [interpret_active_alphabet, testString] using hp

/-- A marked plane cap that retains the selector and uses only binary structural rows. -/
def HasMarkedSelectorCap (p : Palette Qbar 5) : Prop :=
  ∃ c : Code, c.WellFormed p ∧ c.IsPlane ∧ c.Contains 0 ∧
    (∀ r ∈ c.right, r.ports.length = 2) ∧
    ∃ width : c.legs.length = 8, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
      ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
        gadgetValue p c output =
          scalar * (Fourier.selector 2 3).table (output ∘ (finCongr width).symm)

namespace Alphabet

variable {Γ : Type} [Group Γ]

/-- An equality wire has the positive block size as its value on every active dual pair. -/
theorem active_wire_value (A : Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
    (a : Fin 3) :
    (equality Qbar 5 2).onLetters ![(A.lettering ω hω).letter (activeLetter a), (A.lettering ω hω).letter (activeLetter (dualIndex a))] =
      (Fourier.blockSize (activeCharacter a) : Qbar) := by
  let e := Fourier.blockNumber 2 3
  have hd : activeCharacter (dualIndex a) = Fourier.dual (activeCharacter a) := by
    fin_cases a <;> decide
  calc
    _ = ∑ x : Fin 5, (A.lettering ω hω).letter (activeLetter a) x * (A.lettering ω hω).letter (activeLetter (dualIndex a)) x := by
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        Lettering.equality_onLetters (by decide : 0 < 2)
          ![(A.lettering ω hω).letter (activeLetter a), (A.lettering ω hω).letter (activeLetter (dualIndex a))]
    _ = ∑ x : Fin 5, Fourier.blockLetter (-1) ω (activeCharacter a) (e.symm x) *
        Fourier.blockLetter (-1) ω (Fourier.dual (activeCharacter a)) (e.symm x) := by
      simp [Alphabet.lettering, Fourier.lettering, activeLetter, e, hd]
    _ = ∑ x : Fourier.Blocks 2 3, Fourier.blockLetter (-1) ω (activeCharacter a) x *
        Fourier.blockLetter (-1) ω (Fourier.dual (activeCharacter a)) x :=
      Equiv.sum_comp e.symm (fun x : Fourier.Blocks 2 3 => Fourier.blockLetter (-1) ω (activeCharacter a) x *
        Fourier.blockLetter (-1) ω (Fourier.dual (activeCharacter a)) x)
    _ = (if Fourier.dual (activeCharacter a) = Fourier.dual (activeCharacter a)
        then (Fourier.blockSize (activeCharacter a) : Qbar) else 0) :=
      Fourier.blockLetter_pairing (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω
        (activeCharacter a) (Fourier.dual (activeCharacter a))
    _ = _ := ite_eq_left rfl

/-- A numbered picture caps the marked Fourier switch on a palette with implicit equalities. -/
theorem selector_binary_of_picture (A : Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
    {allowed : Set (List (Fin 3))} {word : List (Fin 3)}
    (picture : NumberedPicture dualIndex allowed word) (p : Palette Qbar 5)
    (mode : p.equalities = true) (right : p.right = [])
    (head : p.left[0]? = some (A.tileSelector ω hω word))
    (tiles : ∀ row ∈ picture.internalDarts, A.wordTile ω hω (row.map picture.letter) ∈ p.left) :
    HasMarkedSelectorCap p := by
  let lettering := A.lettering ω hω
  obtain ⟨positive, lookup⟩ := List.getElem?_eq_some_iff.mp head
  let label : Fin p.left.length := ⟨0, positive⟩
  have hub : p.left.get label = tiledSwitch lettering activeLetter word (Fourier.selector 2 3).table := lookup
  have tile (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ j : Fin p.left.length, p.left.get j =
        lettering.tile (fun i : Fin row.length => activeLetter (picture.letter (row.get i))) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (tiles row hr)
    exact ⟨j, hj.trans (NumberedPicture.tile_of_row_word lettering activeLetter picture.letter row).symm⟩
  have wire (e : ℕ) (r : Row e) (hl : r.label = 0) (ha : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = equality Qbar 5 2 := by
    have hnempty : r.ports ≠ [] := by intro hz; simp [hz] at ha
    have hl' : r.label = p.right.length := by rw [right]; exact hl
    exact ⟨Or.inr ⟨mode, hl', hnempty⟩,
      (r.structuralTensor_eq_equality p ⟨mode, hl'⟩).trans (congrArg (equality Qbar 5) ha)⟩
  have hpair (a : Fin 3) : (equality Qbar 5 2).onLetters
      ![lettering.letter (activeLetter a), lettering.letter (activeLetter (dualIndex a))] ≠ 0 := by
    rw [A.active_wire_value ω hω a]
    exact Nat.cast_ne_zero.mpr (Fourier.blockSize_pos (activeCharacter a)).ne'
  exact picture.attached_binaryWire_realizes_with_arity lettering activeLetter p
    (Fourier.selector 2 3).table label 0 hub tile wire hpair

end Alphabet

/-- An equality wire has the positive block size as its value on every active dual pair. -/
theorem active_wire_value (a : Fin 3) :
    (equality Qbar 5 2).onLetters ![(L).letter (activeLetter a), (L).letter (activeLetter (dualIndex a))] =
      (Fourier.blockSize (activeCharacter a) : Qbar) :=
  (originalAlphabet P hn hi).active_wire_value ω hω a

theorem picture_rows_in_background {word : List (Fin 3)}
    (picture : NumberedPicture dualIndex (orientedRelators dualIndex (Set.range (cappingString P hn hi))) word)
    (row : List (Fin picture.map.dartCount)) (hrow : row ∈ picture.internalDarts) :
    row.map picture.letter ∈ backgroundWords P hn hi := by
  rcases picture.internal_words row hrow with h | h
  · obtain ⟨i, hiWord⟩ := h
    exact List.mem_flatMap.mpr ⟨cappingString P hn hi i, List.mem_ofFn.mpr ⟨i, rfl⟩,
      by simp [← hiWord]⟩
  · obtain ⟨v, ⟨i, rfl⟩, h⟩ := h
    exact List.mem_flatMap.mpr ⟨cappingString P hn hi i, List.mem_ofFn.mpr ⟨i, rfl⟩,
      by simp [← h, inverseWord, inverseString]⟩

include hω in
/-- Capping the five-value switch leaves the eight-port selector and a nonzero scalar. -/
theorem family_realizes_selector_binary (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.WellFormed (Family (switch P hn hi w)) ∧ c.IsPlane ∧ c.Contains 0 ∧
      (∀ r ∈ c.right, r.ports.length = 2) ∧
      ∃ width : c.legs.length = 8, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue (Family (switch P hn hi w)) c output =
            scalar * (Fourier.selector 2 3).table (output ∘ (finCongr width).symm) := by
  obtain ⟨picture⟩ := testString_picture P hn hi w hw
  let p : Palette Qbar 5 := Family (switch P hn hi w)
  have left : p.left = tileSelector P hn hi ω hω (testString P hn hi w) ::
      (backgroundWords P hn hi).map (wordTile P hn hi ω hω) := family_left P hn hi ω hω w
  apply (originalAlphabet P hn hi).selector_binary_of_picture ω hω picture p rfl rfl
  · rw [left]
    rfl
  · intro row hr
    rw [left]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, picture_rows_in_background P hn hi picture row hr, rfl⟩)

include hω in
/-- The capped switch realizes the selector up to a nonzero scalar. -/
theorem family_realizes_selector (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.WellFormed (Family (switch P hn hi w)) ∧ c.IsPlane ∧ c.Contains 0 ∧
      ∃ width : c.legs.length = 8, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue (Family (switch P hn hi w)) c output =
            scalar * (Fourier.selector 2 3).table (output ∘ (finCongr width).symm) := by
  obtain ⟨c, h, hp, hc, _, rest⟩ := family_realizes_selector_binary P hn hi ω hω w hw
  exact ⟨c, h, hp, hc, rest⟩

end Undec.FiveValues
