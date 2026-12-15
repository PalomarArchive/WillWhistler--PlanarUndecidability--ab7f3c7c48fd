module

public import Undec

public section

namespace Certified

open Undec

/-- The binary encoding distinguishes natural numbers. -/
theorem encodeNat_injective : Function.Injective encodeNat :=
  Undec.encodeNat_injective

/-- Rational coordinates distinguish the exact values of a presentation. -/
theorem encodeValue_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeValue P) :=
  Undec.encodeValue_injective P

/-- The encoding of inputs distinguishes networks. -/
theorem encodePlaneInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodePlaneInput P) :=
  Undec.encodePlaneInput_injective P

/-- **Theorem A**, bipartite planar Holant on two values. -/
theorem switchFamily_bipartite : SwitchFamilyStatement bipartiteSetting :=
  bipartite_family_results.1

/-- **Theorem A**, planar Holant on three values. -/
theorem switchFamily_holant : SwitchFamilyStatement holantSetting :=
  holant_family_results.1

/-- **Theorem A**, planar #CSP on five values. -/
theorem switchFamily_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) : SwitchFamilyStatement (cspSetting ω) :=
  (csp_family_results ω hω).1

/-- **Theorem B**, bipartite planar Holant on two values. -/
theorem undecidability_bipartite : UndecidabilityStatement bipartiteSetting :=
  bipartite_family_results.2

/-- **Theorem B**, planar Holant on three values. -/
theorem undecidability_holant : UndecidabilityStatement holantSetting :=
  holant_family_results.2

/-- **Theorem B**, planar #CSP on five values. -/
theorem undecidability_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) : UndecidabilityStatement (cspSetting ω) :=
  (csp_family_results ω hω).2

/-- **Theorem C**, the three frameworks. -/
theorem alphabets : AlphabetsStatement :=
  ⟨bipartiteAlphabet, holantAlphabet, cspAlphabet⟩

/-- **Theorem C**, the thresholds. -/
theorem thresholds : ThresholdsStatement := by
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  exact ⟨fun _ _ _ => bipartite_small_virtuallyAbelian,
    fun _ _ _ => holant_small_virtuallyAbelian,
    fun _ _ _ => csp_small_virtuallyAbelian,
    modular_occurs_bipartite, modular_occurs_csp ω hω, three_involutions_occurs_holant⟩

/-- **Theorem D**, the three-, four-, and five-value clauses. -/
theorem belowFiveValues : BelowFiveValuesStatement :=
  ⟨SingleConstraint.hasNetwork_of_belowFourValues, SingleConstraint.hasNetwork_fourValues,
    SingleConstraint.tileSix_for_belowFiveValues⟩

/-- **Theorem 8.10(1)**, the reflected bipartite family on two values. -/
theorem reflectionFamily_bipartite : ReflectionSwitchFamilyStatement bipartiteSetting :=
  Reflection.bipartite_results.1

/-- **Theorem 8.10(2)**, the reflected Holant family on three values. -/
theorem reflectionFamily_holant (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    ReflectionSwitchFamilyStatement (reflectionHolantSetting i) :=
  (Reflection.holant_results i hi).1

/-- **Theorem 8.10(3)**, the reflected planar #CSP family on five values. -/
theorem reflectionFamily_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ReflectionSwitchFamilyStatement (cspSetting ω) :=
  (Reflection.csp_results ω hω).1

/-- The recognition consequences for reflected bipartite planar Holant. -/
theorem reflectionUndecidability_bipartite : ReflectionUndecidabilityStatement bipartiteSetting :=
  Reflection.bipartite_results.2

/-- The recognition consequences for reflected planar Holant. -/
theorem reflectionUndecidability_holant (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    ReflectionUndecidabilityStatement (reflectionHolantSetting i) :=
  (Reflection.holant_results i hi).2

/-- The recognition consequences for reflected planar #CSP. -/
theorem reflectionUndecidability_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ReflectionUndecidabilityStatement (cspSetting ω) :=
  (Reflection.csp_results ω hω).2

end Certified
