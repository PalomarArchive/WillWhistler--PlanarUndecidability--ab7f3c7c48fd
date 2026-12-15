module

public import Undec.Network.FamilyAssembly
public import Undec.Network.ConcreteHardness
public import Undec.Network.SwitchArities
public import Undec.Medial.LoopChains

/-! The switch families and their recognition consequences in the public settings. -/

@[expose] public section

namespace Undec

/-- A switch family whose switch arity has a uniform affine bound in the word length. -/
def LinearArityFamilyStatement (s : Setting) : Prop :=
  ∃ (n : ℕ) (relators : List (Word n)) (background : SetCode) (switch : Word n → TensorCode),
    IsSwitchFamily s relators background switch ∧ ∃ A B : ℕ, ∀ w, (switch w).1.val ≤ A * w.length + B

theorem LinearArityFamilyStatement.switchFamily {s : Setting} (family : LinearArityFamilyStatement s) :
    SwitchFamilyStatement s := by
  obtain ⟨n, relators, background, switch, h, _⟩ := family
  exact ⟨n, relators, background, switch, h⟩

/-- Theorem 8.5 and its undecidability consequences. -/
theorem bipartite_family_linear_arity :
    LinearArityFamilyStatement bipartiteSetting ∧ UndecidabilityStatement bipartiteSetting := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  obtain ⟨family, undecidable⟩ := assemble_concreteSwitchFamily P complete (TwoValues.background P) TwoValues.switch
    TwoValues.switch_computable Recognition.bipartite_counterexampleTests rfl (TwoValues.easy P hn hi) fun w hw =>
      ⟨TwoValues.family_not_vanishes P hn hi w hw, TwoValues.family_not_finiteType P hn hi w hw,
        TwoValues.workingPresentation P w,
        (TwoValues.workingPresentation_denotation P w).trans (TwoValues.family_eq P w).symm,
        TwoValues.workingPresentation_truthTableHard P hn hi w hw⟩
  exact ⟨⟨_, _, _, _, family, TwoValues.switch_arity_le _⟩, undecidable⟩

/-- Theorem 8.6 and its undecidability consequences. -/
theorem holant_family_linear_arity :
    LinearArityFamilyStatement holantSetting ∧ UndecidabilityStatement holantSetting := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  obtain ⟨family, undecidable⟩ := assemble_concreteSwitchFamily P complete (ThreeValues.background P) ThreeValues.switch
    ThreeValues.switch_computable Recognition.holant_counterexampleTests rfl (ThreeValues.easy P hn hi) fun w hw =>
      ⟨ThreeValues.family_not_vanishes P hn hi w hw, ThreeValues.family_not_finiteType P hn hi w hw,
        ThreeValues.workingPresentation P w,
        (ThreeValues.workingPresentation_denotation P w).trans (ThreeValues.family_eq P w).symm,
        ThreeValues.workingPresentation_truthTableHard P hn hi w hw⟩
  exact ⟨⟨_, _, _, _, family, ThreeValues.switch_arity_le _⟩, undecidable⟩

/-- Theorem 8.8 and its undecidability consequences. -/
theorem csp_family_linear_arity (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    LinearArityFamilyStatement (cspSetting ω) ∧ UndecidabilityStatement (cspSetting ω) := by
  obtain ⟨P, complete, perfect, hn, hi⟩ := exists_perfect_base_group
  let _ : Group.IsPerfect P.Group := Group.isPerfect_def.mpr perfect
  obtain ⟨family, undecidable⟩ := assemble_concreteSwitchFamily P complete (FiveValues.background P hn hi) (FiveValues.switch P hn hi)
    (FiveValues.switch_computable P hn hi) (Recognition.csp_counterexampleTests ω hω) rfl
    (FiveValues.family_easy P hn hi ω hω) fun w hw =>
      ⟨FiveValues.family_not_vanishes P hn hi ω hω w hw, FiveValues.family_not_finiteType P hn hi ω hω w hw,
        FiveValues.familyPresentation P hn hi ω hω w,
        FiveValues.familyPresentation_denotation P hn hi ω hω w,
        FiveValues.familyPresentation_truthTableHard P hn hi ω hω w hw⟩
  exact ⟨⟨_, _, _, _, family, FiveValues.switch_arity_le P hn hi⟩, undecidable⟩

theorem bipartite_family_results :
    SwitchFamilyStatement bipartiteSetting ∧ UndecidabilityStatement bipartiteSetting :=
  ⟨bipartite_family_linear_arity.1.switchFamily, bipartite_family_linear_arity.2⟩

theorem holant_family_results :
    SwitchFamilyStatement holantSetting ∧ UndecidabilityStatement holantSetting :=
  ⟨holant_family_linear_arity.1.switchFamily, holant_family_linear_arity.2⟩

theorem csp_family_results (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    SwitchFamilyStatement (cspSetting ω) ∧ UndecidabilityStatement (cspSetting ω) :=
  ⟨(csp_family_linear_arity ω hω).1.switchFamily, (csp_family_linear_arity ω hω).2⟩

end Undec
