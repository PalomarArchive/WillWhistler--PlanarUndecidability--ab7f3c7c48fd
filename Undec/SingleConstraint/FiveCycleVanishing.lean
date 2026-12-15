module

public import Undec.Network.RealSwitches
public import Undec.SingleConstraint.FiveCyclePowerCount

/-! Vanishing of the arity-ten rank-one tensor on five values. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

/-- Every closed planar network of the five-cycle tensor with at least one
constraint vanishes. Unary variables cancel, while the supported incidences
force a lower bound on the total face weight that contradicts Euler's formula. -/
theorem fiveCycleTensor_vanishes {c : Code} (network : c.IsNetwork (cspPalette fiveCycleTensor))
    (active : 0 < c.left.length) : holant (cspPalette fiveCycleTensor) c = 0 :=
  fiveCyclePower_vanishes (by decide : 2 ≤ 2) network active

/-- A nonzero rank-one tensor of arity ten with entries in `{0, 1, -1}`
and no nonvanishing planar network of its copies. -/
theorem fiveCycleTensor_example :
    (∃ f : Fin 10 → Fin 5 → Qbar, fiveCycleTensor = Signature.rankOneTensor f) ∧
    fiveCycleTensor.table ≠ 0 ∧
    (∀ x, fiveCycleTensor.table x ∈ ({0, 1, -1} : Set Qbar)) ∧
    ∀ b, ¬ HasNetwork fiveCycleTensor b := by
  refine ⟨⟨fun i => cycleDifference (i.val : ZMod 5), rfl⟩,
    fiveCycleTensor_nonzero, fiveCycleTensor_entries, ?_⟩
  rintro b ⟨c, network, active, _, nonzero⟩
  exact nonzero (fiveCycleTensor_vanishes network active)

/-- No positive power of the five-cycle tensor has strictly positive readings
under a lettering that grades the equalities. -/
theorem fiveCyclePower_not_positive {Γ : Type} [Group Γ] (p : ℕ) (L : Lettering 5 Γ)
    (grades : L.Grades .csp) (emb : Qbar →ₐ[ℚ] ℂ)
    (H : Subgroup Γ) [H.Normal] (φ : Quasimorphism H) (homogeneous : Quasimorphism.Homogeneous φ)
    (invariant : ∀ (t : Γ) (g : H),
      φ ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = φ g) :
    ¬ ∀ a, L.coefficient (fiveCyclePower p) a ≠ 0 →
      ∃ ha : L.constraintReading a ∈ H, 0 < φ ⟨L.constraintReading a, ha⟩ := by
  let f (i : Fin (5 * p)) := cycleDifference (i.val : ZMod 5)
  let unit : Signature Qbar 5 := ⟨0, fun _ => 1⟩
  have tensor : Signature.rankOneTensorProduct 1 f unit = fiveCyclePower p := by
    change (⟨5 * p, fun x => (1 * ∏ i, f i (x (Fin.castAdd 0 i))) * 1⟩ : Signature Qbar 5) =
      ⟨5 * p, fun x => ∏ i, f i (x i)⟩
    congr 1
    funext x
    simp [Fin.castAdd_zero]
  have nonzero : ∃ x, (Signature.rankOneTensorProduct 1 f unit).table x ≠ 0 := by
    rw [tensor]
    exact Function.ne_iff.mp (fiveCyclePower_nonzero p)
  have real : ∀ x, (emb ((Signature.rankOneTensorProduct 1 f unit).table x)).im = 0 := by
    rw [tensor]
    exact fiveCyclePower_real emb p
  have payload : ∃ x, L.coefficient unit x ≠ 0 ∧ L.constraintReading x = 1 := by
    refine ⟨Fin.elim0, ?_, ?_⟩
    · change (∑ x : Fin 0 → Fin 5, 1 * ∏ i : Fin 0, L.dualLetter (Fin.elim0 i) (x i)) ≠ 0
      simp
    · change (List.ofFn (fun i : Fin 0 => L.deg (Fin.elim0 i))).prod = 1
      simp
  have obstruction := L.real_switch_not_positive 1 f unit (by decide) emb
    (grades 1 (by decide)) (grades 2 (by decide)) (grades 3 (by decide))
    nonzero real payload H φ homogeneous invariant
  rwa [tensor] at obstruction

/-- The real rank-one obstruction applied to the arity-ten example. -/
theorem fiveCycleTensor_not_positive {Γ : Type} [Group Γ] (L : Lettering 5 Γ)
    (grades : L.Grades .csp) (emb : Qbar →ₐ[ℚ] ℂ)
    (H : Subgroup Γ) [H.Normal] (φ : Quasimorphism H) (homogeneous : Quasimorphism.Homogeneous φ)
    (invariant : ∀ (t : Γ) (g : H),
      φ ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = φ g) :
    ¬ ∀ a, L.coefficient fiveCycleTensor a ≠ 0 →
      ∃ ha : L.constraintReading a ∈ H, 0 < φ ⟨L.constraintReading a, ha⟩ :=
  fiveCyclePower_not_positive 2 L grades emb H φ homogeneous invariant

end Undec.SingleConstraint
