module

public import Undec.Network.Reflection.FiveEasy
public import Undec.Network.Reflection.FiveCap
public import Undec.Network.Reflection.Recognition

/-! The reflected planar #CSP switch family on five values. -/

@[expose] public section

namespace Undec.Reflection

open Undec.FiveValues.Reflection

private theorem lowerBound_of_read {Γ : Type} [Group Γ] {H : Subgroup Γ}
    (f : Quasimorphism H) {g : Γ} {x : H} {μ : ℝ} (same : g = x.val) (lower : μ ≤ f x) :
    ∃ h : g ∈ H, μ ≤ f ⟨g, h⟩ := by
  subst g
  exact ⟨x.property, lower⟩

/-- The reflected five-value family and its recognition consequences. -/
theorem csp_results (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ReflectionSwitchFamilyStatement (cspSetting ω) ∧ ReflectionUndecidabilityStatement (cspSetting ω) := by
  obtain ⟨P, complete, perfect, hn, hi⟩ := exists_perfect_base_group
  change ∀ j, TwoLetters.displayed P j ≠ 1 at hn
  change Function.Injective (TwoLetters.displayed P) at hi
  let _ : Group.IsPerfect P.Group := Group.isPerfect_def.mpr perfect
  let A := alphabet P hn hi
  let caps := List.ofFn (cappingString P hn hi)
  let test := testString P hn hi
  have nonempty (u : List (Fin 3)) (hu : u ∈ caps) : u ≠ [] := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact cappingString_ne_nil P hn hi j
  have neutral (u : List (Fin 3)) (hu : u ∈ caps) : A.read u = 1 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact (alphabet_read P hn hi _).trans (cappingString_value P hn hi j)
  have reverseNeutral (u : List (Fin 3)) (hu : u ∈ caps) : A.read u.reverse = 1 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact (alphabet_read P hn hi _).trans (cappingString_reverse_value P hn hi j)
  refine assemble_reflectionSwitchFamily P complete (FiveValues.background caps) (FiveValues.switch ∘ test)
    (FiveValues.switch_computable.comp (testString_computable P hn hi))
    (Recognition.csp_counterexampleTests ω hω) rfl
    (FiveValues.background_closed A ω hω caps nonempty) ?_ ?_ ?_
  · obtain ⟨a, b, length⟩ := testString_length_le P hn hi
    exact ⟨a, b + 8, fun w => (FiveValues.switch_arity (test w)).le.trans (Nat.add_le_add_right (length w) 8)⟩
  · intro w hw
    have count := testString_count P hn hi w hw
    apply FiveValues.family_easy A ω hω caps nonempty (test w)
    refine FiveValues.family_inert A ω hω caps nonempty (test w) (degreeSubgroup P hn hi)
      (degreeQuasimorphism P hn hi) 200 neutral reverseNeutral ?_ ?_
      (degreeQuasimorphism_invariant P hn hi) (degreeQuasimorphism_homogeneous P hn hi) ?_
    · exact lowerBound_of_read (degreeQuasimorphism P hn hi) (x := testElement P hn hi w)
        (alphabet_read P hn hi (test w)) count.1.symm.le
    · exact lowerBound_of_read (degreeQuasimorphism P hn hi) (x := reflectedElement P hn hi w)
        (alphabet_read P hn hi (test w).reverse) count.2.symm.le
    · rw [degreeQuasimorphism_defectBound P hn hi]
      norm_num
  · intro w hw
    let Q := FiveValues.familyPresentation ω hω caps (test w)
    have denotes := FiveValues.familyPresentation_denotation ω hω caps (test w)
    have cap := cspSelectorCap P hn hi ω hω w hw
    obtain ⟨present, infinite, hard⟩ := Undec.FiveValues.hard_of_marked_selector_cap Q rfl rfl (denotes.symm ▸ cap)
    have h0 : ¬ (FiveValues.family ω caps (test w)).Vanishes 0 := denotes ▸ present
    have hinfinite : ¬ (FiveValues.family ω caps (test w)).FiniteType := denotes ▸ infinite
    exact ⟨h0, hinfinite, Q, denotes, hard⟩

end Undec.Reflection
