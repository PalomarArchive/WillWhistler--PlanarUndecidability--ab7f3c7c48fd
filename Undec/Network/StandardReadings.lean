module

public import Undec.Network.StandardPalettes
public import Undec.Network.AlphabetPairing
public import Undec.Network.TilePrograms

/-! Trivial background readings and positive switch readings in the standard letterings. -/

@[expose] public section

namespace Undec

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval map_eval)
open BooleanTensors StandardSwitch TileAlgorithm

private theorem get_zero {A : Type*} (a : A) (as : List A) (i : Fin (a :: as).length)
    (zero : i.val = 0) : (a :: as).get i = a := by
  have eq : i = 0 := Fin.ext zero
  subst i
  rfl

private theorem get_mem_tail {A : Type*} (a : A) (as : List A) (i : Fin (a :: as).length)
    (positive : i.val ≠ 0) : (a :: as).get i ∈ as := by
  refine Fin.cases ?_ ?_ i positive
  · exact fun h => (h rfl).elim
  · exact fun j _ => List.get_mem as j

private theorem reverse_inverse_reading {A G : Type*} [Group G] (deg : A → G) (word : List A) :
    (word.reverse.map fun x => (deg x)⁻¹).prod = ((word.map deg).prod)⁻¹ := by
  induction word with
  | nil => simp
  | cons a w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

private theorem standard_word_trivial {q : ℕ} {G : Type} [Group G] (deg : Fin q → G)
    (word : List (Fin q)) (neutral : (word.map deg).prod = 1) :
    (Lettering.standard q deg).ConstraintReadsTrivially (tensor Qbar (wordGate word)) := by
  intro a support
  exact (Lettering.standard_wordTile_reading deg word a support).trans neutral

namespace TwoValues

open TwoLetters (stable secondLetter involution PresentationData Extension cappingPresentation cappingString
  associatedIso cappingExtensionEquiv unsigned eval_unsigned)
open Medial.RestrictedCables (stateDegree selector_readsTrivially junction_readsTrivially)
open Network.BipartiteCaps (bitTile)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi

noncomputable def degree : Fin 2 → Extension d := ![stable d, secondLetter d]

noncomputable def lettering : Lettering 2 (Extension d) := Lettering.standard 2 (degree P hn hi)

/-- Both cable states have involutory degrees in the two-letter extension. -/
theorem stateDegree_square : ∀ i, stateDegree (degree P hn hi) i ^ 2 = 1 := by
  have square : (stable d * secondLetter d) ^ 2 = 1 := by
    simp [TwoLetters.secondLetter, pow_two]
  intro i
  fin_cases i
  · exact square
  · change (secondLetter d * stable d) ^ 2 = 1
    calc
      _ = (stable d)⁻¹ * (stable d * secondLetter d) ^ 2 * stable d := by
        simp only [pow_two, mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [square]; simp

private theorem relator_reading (i : Fin (m + 1)) : ((cappingString P i).map (degree P hn hi)).prod = 1 := by
  let f := (cappingExtensionEquiv P hn hi).toMonoidHom
  have h := congrArg f ((cappingPresentation P).eval_relator i)
  rw [map_eval, map_one] at h
  have letters : f ∘ PresentedGroup.of = degree P hn hi := by
    funext j
    fin_cases j <;> simp [f, degree]
  change eval (f ∘ PresentedGroup.of) (unsigned (cappingString P i)) = 1 at h
  rw [letters, eval_unsigned] at h
  exact h

private theorem background_reading (word : List (Fin 2)) (legal : word ∈ backgroundWords P) :
    (word.map (degree P hn hi)).prod = 1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp legal
  exact relator_reading P hn hi i

private theorem reverse_structural_reading (word : List (Fin 2)) (legal : word ∈ backgroundWords P) :
    (lettering P hn hi).ReadsTrivially (bitTile Qbar word.reverse) := by
  intro a supported
  have same : List.ofFn a = word.reverse := by
    by_contra no
    apply supported
    exact (Lettering.standard_onLetters (degree P hn hi) _ a).trans (ite_eq_right no)
  change (List.ofFn ((fun g => (degree P hn hi g)⁻¹) ∘ a)).prod = 1
  rw [← List.map_ofFn, same, reverse_inverse_reading, background_reading P hn hi word legal, inv_one]

set_option maxHeartbeats 800000 in
/-- The two-letter homogeneous form certifies the switch readings of the
actual coded palette when the base word is nontrivial. -/
theorem readings (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (palette P Qbar w).SwitchReadings (lettering P hn hi) 0
      (HNN.homogeneousPairQuasimorphism (associatedIso d)) 3 := by
  let deg := degree P hn hi
  constructor
  · intro i first
    change Fin (signature Qbar w :: (backgroundWords P).map (bitTile Qbar)).length at i
    change (lettering P hn hi).ConstraintReadsAtLeast _ _ ((signature Qbar w :: _).get i)
    rw [get_zero _ _ i first, ← tensor_switchGate]
    intro a support
    have tail (x : Fin 12 → Fin 2) (hx : selectorGateTwo x) :
        (Lettering.standard 2 deg).constraintReading x = 1 := by
      apply selector_readsTrivially deg (stateDegree_square P hn hi) x
      intro zero
      have tables : (tensor Qbar selectorGateTwo).table = (Medial.RestrictedCables.selector Qbar).table :=
        eq_of_heq (Signature.mk.inj (tensor_selectorGateTwo Qbar)).2
      have eq : (tensor Qbar selectorGateTwo).table x = 0 :=
        (congrFun tables x).trans ((Lettering.standard_coefficient deg (Medial.RestrictedCables.selector Qbar) x).symm.trans zero)
      exact one_ne_zero ((ite_eq_left hx).symm.trans eq)
    have read := Lettering.standard_switch_reading deg (TwoLetters.testString w) selectorGateTwo tail a support
    let f := HNN.homogeneousPairQuasimorphism (associatedIso d)
    exact ((congrArg f read).trans ((TwoLetters.testString_capping P hn hi w).2 nontrivial)).ge
  · intro i notFirst
    change Fin (signature Qbar w :: (backgroundWords P).map (bitTile Qbar)).length at i
    obtain ⟨word, hw, same⟩ := List.mem_map.mp (get_mem_tail _ _ i notFirst)
    change (lettering P hn hi).ConstraintReadsTrivially ((signature Qbar w :: _).get i)
    rw [← same, ← tensor_wordGate]
    exact standard_word_trivial deg word (background_reading P hn hi word hw)
  · intro S hS
    change S ∈ Medial.RestrictedCables.junction Qbar ::
      ((backgroundWords P).map List.reverse).map (bitTile Qbar) at hS
    rcases List.mem_cons.mp hS with rfl | hS
    · exact junction_readsTrivially deg (stateDegree_square P hn hi)
    · obtain ⟨rev, hr, rfl⟩ := List.mem_map.mp hS
      obtain ⟨word, hw, rfl⟩ := List.mem_map.mp hr
      exact reverse_structural_reading P hn hi word hw
  · intro falseEq
    cases falseEq

include hn hi in
theorem inert (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (palette P Qbar w).Inert firstLabel := by
  let f := HNN.homogeneousPairQuasimorphism (associatedIso d)
  let h := readings P hn hi w nontrivial
  have hh := HNN.homogeneousPairQuasimorphism_homogeneous (associatedIso d)
  have strict : f.defectBound < 3 := by norm_num [f]
  let B := max (|f (degree P hn hi 0)|) (|f (degree P hn hi 1)|)
  have Bnonneg : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have bounds : ∀ i, |f ((lettering P hn hi).deg i)| ≤ B := by
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  constructor
  · intro i hiLabel
    have eq : i = 0 := of_decide_eq_true hiLabel
    subst i
    exact h.vanishes hh strict
  · refine ⟨(B + f.defectBound) / (3 - f.defectBound),
      div_nonneg (add_nonneg Bnonneg f.defectBound_nonneg) (sub_nonneg.mpr strict.le), ?_⟩
    intro c wellFormed planar a supported
    simpa only [firstLabel, Code.switchCount, Function.comp_def, div_mul_eq_mul_div] using
      h.copies_le hh strict Bnonneg bounds c wellFormed planar a supported

end TwoValues

namespace ThreeValues

open ThreeInvolutions (PresentationData Ambient letters letters_square even windowCount windowCount_invariant
  windowCount_homogeneous intoAmbient cappingString cappingString_unsigned presentation testElement)
open TwoLetters (unsigned eval_unsigned)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi

noncomputable def lettering : Lettering 3 (Ambient d) := Lettering.standard 3 (letters d)

/-- The degrees of the three active letters are involutions. -/
theorem letter_square (i : Fin 3) : letters d i * letters d i = 1 := by
  simpa only [pow_two] using letters_square d i

private theorem relator_reading (i : Fin (m + 4)) : ((cappingString P i).map (letters d)).prod = 1 := by
  let f := intoAmbient P hn hi
  have h := congrArg f ((presentation P).eval_relator i)
  rw [map_eval, map_one] at h
  have names : f ∘ PresentedGroup.of = letters d := by
    funext j
    exact ThreeInvolutions.intoAmbient_of P hn hi j
  change eval (f ∘ PresentedGroup.of) ((presentation P).relator i) = 1 at h
  rw [← cappingString_unsigned P i, names, eval_unsigned] at h
  exact h

/-- Both orientations of each three-involution relator read the identity. -/
theorem background_reading (word : List (Fin 3)) (legal : word ∈ backgroundWords P) :
    (word.map (letters d)).prod = 1 := by
  rcases List.mem_append.mp legal with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact relator_reading P hn hi i
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    have inv (k : Fin 3) : (letters d k)⁻¹ = letters d k := inv_eq_of_mul_eq_one_right (letter_square P hn hi k)
    simpa only [inv, relator_reading P hn hi i, inv_one] using reverse_inverse_reading (letters d) (cappingString P i)

/-- The window count on the even subgroup certifies the three-value switch. -/
theorem readings (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (palette P Qbar w).SubgroupSwitchReadings (lettering P hn hi) firstLabel (even d) (windowCount d) 6 := by
  constructor
  · intro i
    change Fin (signature Qbar w :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word))).length at i
    let row := (signature Qbar w :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word))).get i
    change if firstLabel i.val then (lettering P hn hi).ConstraintReadsAtLeastOn (even d) (windowCount d) 6 row
      else (lettering P hn hi).ConstraintReadsTrivially row
    by_cases first : i.val = 0
    · have choose : firstLabel i.val := decide_eq_true first
      rw [ite_eq_left choose]
      have hrow : row = signature Qbar w := get_zero _ _ i first
      rw [hrow]
      intro a support
      have read := Lettering.standard_switch_reading (letters d) (ThreeInvolutions.testString w) (selectingGate 3)
        (selectingGate_reading (letters d) (letter_square P hn hi)) a support
      rw [← eval_unsigned, ThreeInvolutions.testString_value P hn hi w] at read
      have mem : (lettering P hn hi).constraintReading a ∈ even d := read.symm ▸ (testElement P hn hi w).property
      have eq : (⟨(lettering P hn hi).constraintReading a, mem⟩ : even d) = testElement P hn hi w :=
        Subtype.ext read
      exact ⟨mem, by rw [eq, (ThreeInvolutions.testString_capping P hn hi w).2 nontrivial]⟩
    · have choose : ¬firstLabel i.val := fun yes => first (of_decide_eq_true yes)
      rw [ite_eq_right choose]
      obtain ⟨word, legal, hword⟩ := List.mem_map.mp (get_mem_tail _ _ i first)
      change (lettering P hn hi).ConstraintReadsTrivially ((signature Qbar w :: _).get i)
      rw [← hword]
      exact standard_word_trivial (letters d) word (background_reading P hn hi word legal)
  · intro S hS
    change S ∈ [equality Qbar 3 2] at hS
    have eq := List.mem_singleton.mp hS
    subst S
    exact Lettering.standard_grades_holant (letters d) (letter_square P hn hi)
  · intro falseEq
    cases falseEq

include hn hi in
theorem inert (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (palette P Qbar w).Inert firstLabel :=
  (readings P hn hi w nontrivial).inert (windowCount_invariant d) (windowCount_homogeneous d) (by norm_num)

end ThreeValues

end Undec
