module

public import Undec.Network.FiveValuePalette
public import Undec.Network.FourierSelectorReadings
public import Undec.Network.FiniteIndexSwitch
public import Undec.Network.Reflection.Letters
public import Undec.Core.Holant.Complexity.Structured.FramedList

/-! Supported switch readings and the vanishing certificate on five values. -/

@[expose] public section

namespace Undec.FiveValues

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (eval)

namespace Alphabet

open Undec.Core.Holant.Complexity.Structured (reverseOfFnRev)

variable {Γ : Type} [Group Γ] (A : Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

local notation "L₀" => A.lettering ω hω

/-- The two sides of the concatenated tensor have independent Fourier coordinates. -/
theorem tileSelector_coefficient (word : List (Fin 3)) (a : Fin (word.length + 8) → Fin 5) :
    (L₀).coefficient (A.tileSelector ω hω word) a =
      (L₀).coefficient (A.wordTile ω hω word) (a ∘ Fin.castAdd 8) *
      (L₀).coefficient (Fourier.selector 2 3) (a ∘ Fin.natAdd word.length) := by
  let front (x : Fin word.length → Fin 5) :=
    (A.wordTile ω hω word).table x * ∏ j, (L₀).dualLetter (a (Fin.castAdd 8 j)) (x j)
  let rear (y : Fin 8 → Fin 5) :=
    (Fourier.selector 2 3).table y * ∏ j : Fin 8, (L₀).dualLetter (a (Fin.natAdd word.length j)) (y j)
  let split : (Fin (word.length + 8) → Fin 5) ≃ ((Fin word.length → Fin 5) × (Fin 8 → Fin 5)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  change (∑ x : Fin (word.length + 8) → Fin 5,
    ((A.wordTile ω hω word).table (x ∘ Fin.castAdd 8) *
      (Fourier.selector 2 3).table (x ∘ Fin.natAdd word.length)) *
        ∏ i : Fin (word.length + 8), (L₀).dualLetter (a i) (x i)) =
      (∑ x, front x) * ∑ y, rear y
  calc
    _ = ∑ state : (Fin word.length → Fin 5) × (Fin 8 → Fin 5), front state.1 * rear state.2 := by
      refine Fintype.sum_equiv split _ _ fun x => ?_
      rw [Fin.prod_univ_add]
      change _ = front (x ∘ Fin.castAdd 8) * rear (x ∘ Fin.natAdd word.length)
      dsimp [front, rear]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A supported coordinate reads the tile word, with the same choice of orientation. -/
theorem tileSelector_readings (word : List (Fin 3)) (a : Fin (word.length + 8) → Fin 5)
    (ha : (L₀).coefficient (A.tileSelector ω hω word) a ≠ 0) :
    (L₀).constraintReading a = A.read word ∧ (L₀).constraintReading (a ∘ Fin.rev) = A.read word.reverse := by
  have h := mul_ne_zero_iff.mp ((A.tileSelector_coefficient ω hω word a) ▸ ha)
  have hfront : a ∘ Fin.castAdd 8 = fun i => activeLetter (word.get i) := by
    by_contra hs
    exact h.1 (((L₀).coefficient_tile (fun i => activeLetter (word.get i)) (a ∘ Fin.castAdd 8)).trans
      (ite_eq_right (Ne.symm hs)))
  have htail : (L₀).constraintReading (a ∘ Fin.natAdd word.length) = 1 ∧
      (L₀).constraintReading ((a ∘ Fin.natAdd word.length) ∘ Fin.rev) = 1 :=
    Fourier.selector_readings (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω
      (Fourier.cyclicDegree _ A.square) (Fourier.cyclicDegree _ A.cube) (a ∘ Fin.natAdd word.length) h.2
  constructor
  · calc
      _ = (L₀).constraintReading (a ∘ Fin.castAdd 8) * (L₀).constraintReading (a ∘ Fin.natAdd word.length) := by
        unfold Lettering.constraintReading
        rw [List.ofFn_add, List.prod_append]
        rfl
      _ = _ := by rw [hfront, htail.1, mul_one, A.reading_activeString ω hω]
  · have split : (L₀).constraintReading (a ∘ Fin.rev) =
        (L₀).constraintReading ((a ∘ Fin.natAdd word.length) ∘ Fin.rev) *
          (L₀).constraintReading ((a ∘ Fin.castAdd 8) ∘ Fin.rev) := by
        unfold Lettering.constraintReading
        simp only [Function.comp_apply]
        rw [← reverseOfFnRev (fun j => (L₀).deg (a j)), List.ofFn_add, List.reverse_append, List.prod_append,
          reverseOfFnRev, reverseOfFnRev]
        rfl
    rw [split, htail.2, one_mul, hfront]
    simp only [Lettering.constraintReading, Function.comp_apply, A.lettering_active_degree, Alphabet.read]
    rw [← reverseOfFnRev (fun j => A.degree (word.get j))]
    change (List.ofFn (A.degree ∘ word.get)).reverse.prod = _
    rw [← List.map_ofFn, List.ofFn_get, List.map_reverse]

end Alphabet

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

local notation "L" => cspLettering P hn hi ω hω
local notation "Family" => Setting.family (cspSetting ω) (background P hn hi)

theorem tileSelector_coefficient (word : List (Fin 3)) (a : Fin (word.length + 8) → Fin 5) :
    (L).coefficient (tileSelector P hn hi ω hω word) a =
      (L).coefficient (wordTile P hn hi ω hω word) (a ∘ Fin.castAdd 8) *
      (L).coefficient (Fourier.selector 2 3) (a ∘ Fin.natAdd word.length) :=
  (originalAlphabet P hn hi).tileSelector_coefficient ω hω word a

theorem tileSelector_reading (word : List (Fin 3)) (a : Fin (word.length + 8) → Fin 5)
    (ha : (L).coefficient (tileSelector P hn hi ω hω word) a ≠ 0) :
    (L).constraintReading a = eval (degreeAlphabet P hn hi) (TwoLetters.unsigned word) := by
  rw [TwoLetters.eval_unsigned]
  exact ((originalAlphabet P hn hi).tileSelector_readings ω hω word a ha).1

/-- The nontrivial test words exceed the quasimorphism's defect at the switch label. -/
theorem family_switchReadings (w : Word n) (hw : ¬ P.wordProblem w) :
    (Family (switch P hn hi w)).SubgroupSwitchReadings L (fun j => decide (j = 0)) (degreeSubgroup P hn hi)
      (degreeQuasimorphism P hn hi) 14 := by
  let p : Palette Qbar 5 := Family (switch P hn hi w)
  change p.SubgroupSwitchReadings L (fun j => decide (j = 0)) (degreeSubgroup P hn hi)
    (degreeQuasimorphism P hn hi) 14
  let words := backgroundWords P hn hi
  have left : p.left = tileSelector P hn hi ω hω (testString P hn hi w) ::
      words.map (wordTile P hn hi ω hω) := family_left P hn hi ω hω w
  constructor
  · intro j
    by_cases hj : j.val = 0
    · simp only [hj, decide_true, ite_true]
      have atLabel : p.left.get j = tileSelector P hn hi ω hω (testString P hn hi w) := by
        rw [List.get_eq_getElem]
        simp only [left, hj]
        rfl
      rw [atLabel]
      intro letters supported
      have hreading := tileSelector_reading P hn hi ω hω (testString P hn hi w) letters supported
      have h : (L).constraintReading letters ∈ degreeSubgroup P hn hi :=
        hreading.symm ▸ testRead_in_degreeSubgroup P hn hi w
      refine ⟨h, ?_⟩
      have same : (⟨(L).constraintReading letters, h⟩ : degreeSubgroup P hn hi) = testElement P hn hi w :=
        Subtype.ext hreading
      exact le_of_eq (((congrArg (degreeQuasimorphism P hn hi) same).trans
        ((testString_capping P hn hi w).2 hw)).symm)
    · simp only [hj, decide_false, Bool.false_eq_true, ite_false]
      apply background_reads_trivially P hn hi ω hω
      have leftLength : p.left.length = words.length + 1 :=
        (congrArg List.length left).trans (congrArg Nat.succ (List.length_map _))
      have hlt : j.val < words.length + 1 := j.isLt.trans_le leftLength.le
      let i : Fin words.length := ⟨j.val - 1, by omega⟩
      have index : j.val = i.val + 1 := by dsimp [i]; omega
      have atLabel : p.left.get j = wordTile P hn hi ω hω (words.get i) := by
        have lookup : p.left[j.val]? = some (wordTile P hn hi ω hω (words.get i)) := by
          rw [index, left, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
          rfl
        exact Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans lookup)
      rw [atLabel, background_left P hn hi ω hω]
      exact List.mem_map.mpr ⟨words.get i, List.get_mem _ _, rfl⟩
  · intro S hs
    change S ∈ ([] : List (Signature Qbar 5)) at hs
    exact (List.not_mem_nil hs).elim
  · intro _ k hk
    exact cspLettering_grades P hn hi ω hω k hk

include hω in
/-- The chosen switch is inert on the nontrivial inputs. -/
theorem family_inert (w : Word n) (hw : ¬ P.wordProblem w) :
    (Family (switch P hn hi w)).Inert (fun j => decide (j = 0)) :=
  (family_switchReadings P hn hi ω hω w hw).inert (degreeQuasimorphism_invariant P hn hi)
    (degreeQuasimorphism_homogeneous P hn hi) (by norm_num)

end Undec.FiveValues
