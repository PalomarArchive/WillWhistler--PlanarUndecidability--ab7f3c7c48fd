module

public import Undec.Network.Reflection.ThreePalette
public import Undec.Network.Reflection.TileAlgorithm
public import Undec.Network.Reflection.Letters

/-! Reflection closure and the positive readings of the two switch labels. -/

@[expose] public section

namespace Undec.Reflection.Three

open SmallPresentationStatements (FP Word)
open ReflectedHNN (threeDual threeDegree threeTestString pairCount threeCappingString)
open Undec.Core.Holant.Complexity.Structured (reverseOfFnRev)
open Network.Caps (tiledSwitch inverseWord)
open TileAlgorithm (prefixLabels)
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] reflectionHolantSetting

variable {n m : ℕ} (i : Qbar) (hiRoot : IsPrimitiveRoot i 4)

/-- The native switch tensor in any lettering with the specified coordinate functions. -/
noncomputable def switchTensor {Γ : Type} (degree : Fin 3 → Γ) (w : Word n) : Signature Qbar 3 :=
  tiledSwitch (lettering i (fourthRoot_sq i hiRoot) degree) id (threeTestString w) (Fourier.selector 2 1).table

theorem mirror_eq (w : Word n) :
    (reflectionHolantSetting i).tensor (mirror w) = ((reflectionHolantSetting i).tensor (switch w)).reflect :=
  (reflectionHolantSetting i).tensor_reflect (switch w)

theorem family_left {Γ : Type} (degree : Fin 3 → Γ) (P : FP n m) (w : Word n) :
    (family i P w).left = switchTensor i hiRoot degree w :: (switchTensor i hiRoot degree w).reflect ::
      (backgroundWords P).map (fun word => (lettering i (fourthRoot_sq i hiRoot) degree).tile word.get) := by
  unfold family
  rw [Setting.reflectionFamily_left, mirror_eq, background_left i hiRoot degree P]
  rw [show (reflectionHolantSetting i).tensor (switch w) = switchTensor i hiRoot degree w from
    tensor_switchCode i hiRoot degree (threeTestString w)]

private theorem reverse_mem_backgroundWords (P : FP n m) {word : List (Fin 3)}
    (h : word ∈ backgroundWords P) : word.reverse ∈ backgroundWords P := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (by simpa using hu)

include hiRoot in
theorem background_closed (P : FP n m) :
    ((reflectionHolantSetting i).palette (background P)).ReflectionClosed := by
  let L := lettering i (fourthRoot_sq i hiRoot) (fun _ => ())
  constructor
  · rw [background_left i hiRoot (fun _ => ()) P]
    intro t ht
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp ht
    change (L.tile word.get).reflect ∈ _
    rw [show (L.tile word.get).reflect = L.tile word.reverse.get from L.wordTile_reflect id word]
    exact List.mem_map_of_mem (reverse_mem_backgroundWords P hword)
  · intro t ht
    change t ∈ [equality Qbar 3 2] at ht
    change t.reflect ∈ [equality Qbar 3 2]
    obtain rfl := List.mem_singleton.mp ht
    exact List.mem_singleton.mpr (Signature.reflect_equality (K := Qbar) (d := 3) 2)

include hiRoot in
theorem family_closed (P : FP n m) (w : Word n) : (family i P w).ReflectionClosed :=
  (reflectionHolantSetting i).reflectionFamily_closed _ _ _ (background_closed i hiRoot P) (mirror_eq i w)

private theorem tiledSwitch_coefficient {Γ : Type} (L : Lettering 3 Γ)
    (word : List (Fin 3)) (a : Fin (word.length + 8) → Fin 3) :
    L.coefficient (tiledSwitch L id word (Fourier.selector 2 1).table) a =
      L.coefficient (L.tile word.get) (a ∘ Fin.castAdd 8) *
        L.coefficient (Fourier.selector 2 1) (a ∘ Fin.natAdd word.length) := by
  let front (x : Fin word.length → Fin 3) :=
    (L.tile word.get).table x * ∏ j, L.dualLetter (a (Fin.castAdd 8 j)) (x j)
  let rear (y : Fin 8 → Fin 3) :=
    (Fourier.selector 2 1).table y * ∏ j : Fin 8, L.dualLetter (a (Fin.natAdd word.length j)) (y j)
  let split : (Fin (word.length + 8) → Fin 3) ≃ ((Fin word.length → Fin 3) × (Fin 8 → Fin 3)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  change (∑ x : Fin (word.length + 8) → Fin 3,
    ((L.tile word.get).table (x ∘ Fin.castAdd 8) *
      (Fourier.selector 2 1).table (x ∘ Fin.natAdd word.length)) *
        ∏ j : Fin (word.length + 8), L.dualLetter (a j) (x j)) = (∑ x, front x) * ∑ y, rear y
  calc
    _ = ∑ s : (Fin word.length → Fin 3) × (Fin 8 → Fin 3), front s.1 * rear s.2 := by
      refine Fintype.sum_equiv split _ _ fun x => ?_
      rw [Fin.prod_univ_add]
      change _ = front (x ∘ Fin.castAdd 8) * rear (x ∘ Fin.natAdd word.length)
      dsimp [front, rear]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem word_tile_reading {Γ : Type} [Group Γ] (L : Lettering 3 Γ)
    (word : List (Fin 3)) (a : Fin word.length → Fin 3) (support : L.coefficient (L.tile word.get) a ≠ 0) :
    L.constraintReading a = (word.map L.deg).prod := by
  have head : a = word.get := by
    by_contra h
    exact support ((L.coefficient_tile _ _).trans (ite_eq_right (Ne.symm h)))
  subst a
  change (List.ofFn (L.deg ∘ word.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

variable (P : FP n m) (hn : ∀ j, TwoLetters.displayed P j ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "D" => ThreeInvolutions.PresentationData P hn hi
local notation "degree" => threeDegree D
local notation "letters" => lettering i (fourthRoot_sq i hiRoot) degree

private theorem word_neutral (word : List (Fin 3)) (hw : word ∈ backgroundWords P) :
    (word.map degree).prod = 1 := by
  have rel (word : List (Fin 3)) (hw : word ∈ relatorWords P) : (word.map degree).prod = 1 := by
    obtain ⟨u, hu, hword⟩ := List.mem_flatMap.mp hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    have hprod := ReflectedHNN.threeCappingString_value P hn hi j
    simp at hword
    rcases hword with rfl | rfl
    · exact hprod
    · have he : (degree ∘ threeDual) = (fun x => (degree x)⁻¹) :=
        funext (ReflectedHNN.threeDegree_dual D)
      have inv : ((inverseWord threeDual (threeCappingString P j)).map degree).prod =
          ((threeCappingString P j).map degree).prod⁻¹ := by
        rw [List.prod_inv_reverse]
        simp only [inverseWord, List.map_map, List.map_reverse, he]
        rfl
      rw [inv, hprod, inv_one]
  rcases List.mem_append.mp hw with h | h
  · exact rel word h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    rw [ReflectedHNN.threeDegree_reverse, rel u hu, map_one, inv_one]

private theorem switch_positive (w : Word n) (hw : ¬ P.wordProblem w) :
    (letters).ConstraintReadsAtLeast (pairCount D) 3 (switchTensor i hiRoot degree w) := by
  intro a supported
  let word := threeTestString w
  change Fin (word.length + 8) → Fin 3 at a
  have hsplit := tiledSwitch_coefficient letters word a
  have hs := mul_ne_zero_iff.mp (hsplit ▸ supported)
  have hfront := word_tile_reading letters word (a ∘ Fin.castAdd 8) hs.1
  have htail : (letters).constraintReading (a ∘ Fin.natAdd word.length) = 1 :=
    selector_readsTrivially i (fourthRoot_sq i hiRoot) degree
    (ReflectedHNN.threeDegree_dual D) (a ∘ Fin.natAdd word.length) hs.2
  have hall : (letters).constraintReading a = (word.map degree).prod := by
    calc
      _ = (letters).constraintReading (a ∘ Fin.castAdd 8) *
          (letters).constraintReading (a ∘ Fin.natAdd word.length) := by
        unfold Lettering.constraintReading
        rw [List.ofFn_add, List.prod_append]
        rfl
      _ = _ := by rw [hfront, htail, mul_one]; rfl
  exact ((congrArg (pairCount D) hall).trans (ReflectedHNN.threeTestString_pairCount P hn hi w hw)).ge

set_option maxHeartbeats 600000 in
private theorem mirror_positive (w : Word n) (hw : ¬ P.wordProblem w) :
    (letters).ConstraintReadsAtLeast (pairCount D) 3 (switchTensor i hiRoot degree w).reflect := by
  intro a supported
  change Fin ((threeTestString w).length + 8) → Fin 3 at a
  have good := switch_positive i hiRoot P hn hi w hw (a ∘ Fin.rev)
    (((letters).coefficient_reflect (switchTensor i hiRoot degree w) a) ▸ supported)
  have compare := ReflectedHNN.threePairCount_reverse D (List.ofFn a)
  change 3 ≤ pairCount D ((List.ofFn (degree ∘ a)).prod)
  rw [← List.map_ofFn, ← compare, reverseOfFnRev, List.map_ofFn]
  exact good

include hiRoot hn hi in
/-- The switch and its reflection vanish together on nontrivial input words. -/
theorem family_inert (w : Word n) (hw : ¬ P.wordProblem w) :
    (family i P w).Inert (prefixLabels 2) := by
  apply Palette.inert_of_readings (L := letters) (f := pairCount D) (μ := 3)
  · rw [family_left i hiRoot degree P w]
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact switch_positive i hiRoot P hn hi w hw
    refine Fin.cases ?_ (fun l => ?_) k
    · exact mirror_positive i hiRoot P hn hi w hw
    have hnot : ¬ prefixLabels 2 l.succ.succ.val := by simp [prefixLabels]
    rw [ite_eq_right hnot]
    change (letters).ConstraintReadsTrivially (((backgroundWords P).map
      (fun word => (letters).tile word.get)).get l)
    obtain ⟨word, hword, hr⟩ := List.mem_map.mp (List.get_mem _ l)
    rw [← hr]
    intro a support
    exact (word_tile_reading letters word a support).trans (word_neutral P hn hi word hword)
  · rw [family_right]
    intro S hs
    obtain rfl := List.mem_singleton.mp hs
    exact equality_readsTrivially i (fourthRoot_sq i hiRoot) degree (ReflectedHNN.threeDegree_dual D)
  · rw [family_finite]
    simp
  · exact ReflectedHNN.pairCount_homogeneous D
  · change (HNN.homogeneousPairQuasimorphism (ThreeInvolutions.associatedIso D)).defectBound < 3
    norm_num

end Undec.Reflection.Three
