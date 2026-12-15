module

public import Undec.Network.Reflection.Recognition
public import Undec.Network.Reflection.TwoEasy
public import Undec.Network.Reflection.TwoHard
public import Undec.Network.Reflection.ThreeEasy
public import Undec.Network.Reflection.ThreeHard
public import Undec.Recognition.ReflectionValues

/-! The reflection-closed switch families and their recognition consequences. -/

@[expose] public section

namespace Undec.Reflection

/-- Reflected bipartite planar Holant on two values with Boolean entries. -/
theorem bipartite_results :
    ReflectionSwitchFamilyStatement bipartiteSetting ∧ ReflectionUndecidabilityStatement bipartiteSetting := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  refine assemble_reflectionSwitchFamily P complete (TwoValues.background P) TwoValues.switch
    TwoValues.switch_computable Recognition.bipartite_counterexampleTests rfl
    (TwoValues.background_closed P) TwoValues.switch_arity_le (TwoValues.family_easy P hn hi) ?_
  intro w hw
  exact ⟨TwoValues.family_not_vanishes P hn hi w hw, TwoValues.family_not_finiteType P hn hi w hw,
    TwoValues.workingPresentation P w,
    (TwoValues.workingPresentation_denotation P w).trans (TwoValues.family_eq P w).symm,
    TwoValues.workingPresentation_truthTableHard P hn hi w hw⟩

/-- Reflected planar Holant on three values with fourth-root entries. -/
theorem holant_results (i : Qbar) (hiRoot : IsPrimitiveRoot i 4) :
    ReflectionSwitchFamilyStatement (reflectionHolantSetting i) ∧
      ReflectionUndecidabilityStatement (reflectionHolantSetting i) := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  refine assemble_reflectionSwitchFamily P complete (Three.background P) Three.switch
    (Three.switch_computable _) (Recognition.reflectionHolant_counterexampleTests i hiRoot) rfl
    (Three.background_closed i hiRoot P) (Three.switch_linear_arity _) (Three.family_easy i hiRoot P hn hi) ?_
  intro w hw
  exact ⟨Three.family_not_vanishes P hn hi i hiRoot w hw, Three.family_not_finiteType P hn hi i hiRoot w hw,
    Three.workingPresentation i hiRoot P w, Three.workingPresentation_denotation i hiRoot P w,
    Three.workingPresentation_truthTableHard i hiRoot P hn hi w hw⟩

end Undec.Reflection
