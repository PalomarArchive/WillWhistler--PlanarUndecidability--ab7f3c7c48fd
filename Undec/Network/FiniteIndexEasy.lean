module

public import Undec.Network.FiniteType
public import Undec.Network.TileTractability

/-! The easy side for any subgroup switch with tame structural tensors. -/

@[expose] public section

namespace Undec.Palette.SubgroupSwitchReadings

/-- Under the finite-index switch hypotheses, selected constraints vanish in
closed networks. With tiles outside the selection and tame structural factors,
the palette has a polynomial-time evaluator and finite type. -/
theorem easy {q : ℕ} {Γ : Type} [Group Γ] {p : Palette Qbar q} {L : Lettering q Γ}
    {selected : ℕ → Bool} {H : Subgroup Γ} [H.Normal] [H.FiniteIndex]
    {f : Quasimorphism H} {μ : ℝ} (readings : p.SubgroupSwitchReadings L selected H f μ)
    (invariant : ∀ (t : Γ) (g : H),
      f ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = f g)
    (homogeneous : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ)
    (tiles : L.TiledOutside p selected) (tame : L.Tame p) :
    (∀ label, selected label → p.Vanishes label) ∧ p.PolynomialTime ∧ p.FiniteType := by
  have inert := readings.inert invariant homogeneous strict
  exact ⟨inert.vanishes, p.polynomialTime_of_inert_tiles L inert tiles, p.finiteType_of_inert L inert tiles tame⟩

end Undec.Palette.SubgroupSwitchReadings
