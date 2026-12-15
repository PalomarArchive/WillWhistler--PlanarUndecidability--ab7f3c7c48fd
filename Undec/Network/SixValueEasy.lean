module

public import Undec.Network.SixValuePalette
public import Undec.Network.SixValueProgram
public import Undec.Network.StandardReadings
public import Undec.Network.BinaryWireCaps
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! The switch readings and the easy side of the six-value family. -/

@[expose] public section

namespace Undec.SixValues

open SmallPresentationStatements (FP)
open ThreeInvolutions (PresentationData Ambient letters even windowCount windowCount_invariant
  windowCount_homogeneous testElement testString)
open TileAlgorithm
open scoped BigOperators

variable {Γ : Type} [Group Γ]

private theorem wordTile_reading (degrees : Fin 3 → Γ) (word : List (Fin 3))
    (a : Fin word.length → Fin 6) (support : (lettering degrees).coefficient (wordTile Qbar word) a ≠ 0) :
    (lettering degrees).constraintReading a = (word.map degrees).prod := by
  let L := lettering degrees
  have eq : activeLetter ∘ word.get = a := by
    by_contra h
    exact support ((L.coefficient_tile _ _).trans (ite_eq_right h))
  subst a
  change (List.ofFn fun i => degree degrees (activeLetter (word.get i))).prod = _
  simp only [degree_activeLetter]
  change (List.ofFn (degrees ∘ word.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

private theorem tileLoop_coefficient (degrees : Fin 3 → Γ) (word : List (Fin 3))
    (a : Fin (word.length + 4) → Fin 6) :
    (lettering degrees).coefficient (tileLoop Qbar word) a =
      (lettering degrees).coefficient (wordTile Qbar word) (a ∘ Fin.castAdd 4) *
        (lettering degrees).coefficient (payload Qbar) (a ∘ Fin.natAdd word.length) := by
  let L := lettering degrees
  let front (x : Fin word.length → Fin 6) :=
    (wordTile Qbar word).table x * ∏ j, L.dualLetter (a (Fin.castAdd 4 j)) (x j)
  let rear (y : Fin 4 → Fin 6) :=
    (payload Qbar).table y * ∏ j : Fin 4, L.dualLetter (a (Fin.natAdd word.length j)) (y j)
  let split : (Fin (word.length + 4) → Fin 6) ≃ ((Fin word.length → Fin 6) × (Fin 4 → Fin 6)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  change (∑ x : Fin (word.length + 4) → Fin 6,
    ((wordTile Qbar word).table (x ∘ Fin.castAdd 4) * (payload Qbar).table (x ∘ Fin.natAdd word.length)) *
      ∏ i : Fin (word.length + 4), L.dualLetter (a i) (x i)) = (∑ x, front x) * ∑ y, rear y
  calc
    _ = ∑ state : (Fin word.length → Fin 6) × (Fin 4 → Fin 6), front state.1 * rear state.2 := by
      refine Fintype.sum_equiv split _ _ fun x => ?_
      rw [Fin.prod_univ_add]
      change _ = front (x ∘ Fin.castAdd 4) * rear (x ∘ Fin.natAdd word.length)
      dsimp [front, rear]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Every nonzero coefficient of a switched tile reads its test word. -/
theorem tileLoop_reading (degrees : Fin 3 → Γ) (square : ∀ i, degrees i * degrees i = 1)
    (word : List (Fin 3)) (a : Fin (word.length + 4) → Fin 6)
    (support : (lettering degrees).coefficient (tileLoop Qbar word) a ≠ 0) :
    (lettering degrees).constraintReading a = (word.map degrees).prod := by
  obtain ⟨front, rear⟩ := mul_ne_zero_iff.mp ((tileLoop_coefficient degrees word a) ▸ support)
  have head := wordTile_reading degrees word (a ∘ Fin.castAdd 4) front
  have tail : (lettering degrees).constraintReading (a ∘ Fin.natAdd word.length) = 1 :=
    loop_readsTrivially degrees square _ rear
  calc
    _ = (lettering degrees).constraintReading (a ∘ Fin.castAdd 4) *
        (lettering degrees).constraintReading (a ∘ Fin.natAdd word.length) := by
      unfold Lettering.constraintReading
      rw [List.ofFn_add, List.prod_append]
      rfl
    _ = _ := by rw [head, tail, mul_one]

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi
local notation "L₆" => lettering (letters d)

/-- The even-subgroup count certifies all nontrivial inputs of the six-value family. -/
theorem readings (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    (palette P Qbar w).SubgroupSwitchReadings L₆ firstLabel (even d) (windowCount d) 6 := by
  let bg := (backgroundWords P).map (wordTile Qbar)
  let hub := tileLoop Qbar (testString w)
  constructor
  · change ∀ j : Fin (hub :: bg).length,
      if firstLabel j.val then (L₆).ConstraintReadsAtLeastOn (even d) (windowCount d) 6 ((hub :: bg).get j)
      else (L₆).ConstraintReadsTrivially ((hub :: bg).get j)
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (L₆).ConstraintReadsAtLeastOn (even d) (windowCount d) 6 hub
      intro a support
      have hread := tileLoop_reading (letters d) (ThreeValues.letter_square P hn hi) (testString w) a support
      rw [← TwoLetters.eval_unsigned, ThreeInvolutions.testString_value P hn hi w] at hread
      have mem : (L₆).constraintReading a ∈ even d := hread.symm ▸ (testElement P hn hi w).property
      have eq : (⟨(L₆).constraintReading a, mem⟩ : even d) = testElement P hn hi w := Subtype.ext hread
      exact ⟨mem, by rw [eq, (ThreeInvolutions.testString_capping P hn hi w).2 nontrivial]⟩
    · change (L₆).ConstraintReadsTrivially (bg.get i)
      obtain ⟨word, legal, eq⟩ := List.mem_map.mp (List.get_mem bg i)
      rw [← eq]
      intro a support
      exact (wordTile_reading (letters d) word a support).trans
        (ThreeValues.background_reading P hn hi word legal)
  · intro S hs
    exact (List.not_mem_nil hs).elim
  · intro _ k positive
    exact equality_readsTrivially (letters d) (ThreeValues.letter_square P hn hi) positive

include hn hi in
theorem inert (w : Word n) (nontrivial : ¬ P.wordProblem w) : (palette P Qbar w).Inert firstLabel :=
  (readings P hn hi w nontrivial).inert (windowCount_invariant d) (windowCount_homogeneous d) (by norm_num)

include hn hi in
/-- A nontrivial input makes the switch vanish and leaves a polynomial-time finite-type palette. -/
theorem easy (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    let S := setting.family (background P) (switch w)
    S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType := by
  rw [family_eq]
  let working := workingPresentation P w
  have denotation : working.denotation = palette P Qbar w := workingPresentation_denotation P w
  rw [← denotation]
  let hub := tileLoop Qbar (testString w)
  let words := (backgroundWords P).map (List.map activeLetter)
  have left : working.denotation.left = hub :: words.map (fun row => (L₆).tile row.get) := by
    rw [denotation]
    change hub :: (backgroundWords P).map (wordTile Qbar) = _
    congr 1
    simp only [words, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro row _
    exact (wordTile_eq_tile (letters d) row).trans
      (Network.Caps.NumberedPicture.tile_of_row_word L₆ id activeLetter row)
  have inactive : working.denotation.Inert firstLabel := denotation.symm ▸ inert P hn hi w nontrivial
  have right : working.denotation.right = [] := by rw [denotation]; rfl
  have mode : working.denotation.equalities = true := by rw [denotation]; rfl
  let data := unitBackground (P := working) (L := L₆) hub words left
    (weights working) (zero_mem working) (one_mem working)
    (structuralProgram working) (structuralProgram_correct working (letters d) right)
  exact ⟨inactive.vanishes 0 rfl, working.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm inactive),
    working.denotation.finiteType_of_inert L₆ inactive (tiledOutside_firstLabel hub words left)
      (lettering_tame (letters d) working.denotation right mode)⟩

end Undec.SixValues
