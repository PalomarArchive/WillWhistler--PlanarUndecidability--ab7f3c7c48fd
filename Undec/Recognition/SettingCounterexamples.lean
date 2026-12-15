module

public import Undec.Network.FinitePaletteField
public import Undec.Recognition.CoordinateArithmetic
public import Undec.Recognition.Counterexamples

/-! Effective counterexample tests for any fixed finite list of algebraic entries. -/

@[expose] public section

namespace Undec.Recognition

/-- A common number field for the permitted entries supplies all three
counterexample tests in a fixed setting. -/
theorem setting_counterexampleTests (s : Setting) : CounterexampleTests s := by
  obtain ⟨P, _, values, correct⟩ := Presentation.exists_with_constants
    (⟨[], [], false⟩ : Palette Qbar s.domain) s.entries.get
  let _ := P.coordinatePrimcodable
  have entries : (List.ofFn values).map P.intoQbar = s.entries := by
    rw [List.map_ofFn, show (P.intoQbar ∘ values) = s.entries.get from funext correct, List.ofFn_get]
  exact counterexampleTests s (List.ofFn values) P.intoQbar P.intoQbar.injective entries
    P.fieldAdd_primrec P.fieldMul_primrec

end Undec.Recognition
