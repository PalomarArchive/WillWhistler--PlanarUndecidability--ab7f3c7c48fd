module

public import Undec.Recognition.SettingCounterexamples

/-! The four recognition consequences of a switch family in any setting. -/

@[expose] public section

namespace Undec.Recognition

/-- Theorem 5.5 for a computable family of signature sets with designated
switches and a complete base word problem. -/
theorem undecidability_of_complete_family {s : Setting} {n : ℕ} {relators : List (Word n)}
    {member : Word n → SetCode × ℕ} (family : IsDesignatedSwitchFamily s relators member)
    (complete : Sigma01Complete (IsTrivialWord relators)) : UndecidabilityStatement s := by
  let tests := setting_counterexampleTests s
  exact ⟨family.tractabilityUndecidable, family.finiteTypeUndecidable,
    family.vanishingComplete complete tests.vanishing tests.indistinguishability, tests.noBound⟩

end Undec.Recognition
