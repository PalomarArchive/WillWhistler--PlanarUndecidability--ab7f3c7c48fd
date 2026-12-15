module

public import Undec.Group.FiniteIndexBounds
public import Undec.Network.Switch

/-! The switch lemma for normal finite-index subgroups. -/

@[expose] public section

namespace Undec

variable {q : ℕ} {Γ : Type} [Group Γ]

/-- Selected constraints vanish in closed networks and their number in a nonzero
gadget is bounded linearly in the number of legs. -/
structure Palette.Inert (p : Palette Qbar q) (selected : ℕ → Bool) : Prop where
  vanishes : ∀ i, selected i → p.Vanishes i
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : Code, c.WellFormed p → c.IsPlane →
      ∀ x : Fin c.legs.length → Fin q, gadgetValue p c x ≠ 0 →
        (c.left.countP (selected ∘ Row.label) : ℝ) ≤ C * (c.legs.length : ℝ)

/-- The selected constraints read in the subgroup and their readings have
quasimorphism value at least `μ`. -/
def Lettering.ConstraintReadsAtLeastOn (L : Lettering q Γ) (H : Subgroup Γ)
    (f : Quasimorphism H) (μ : ℝ) (S : Signature Qbar q) : Prop :=
  ∀ a, L.coefficient S a ≠ 0 →
    ∃ h : L.constraintReading a ∈ H, μ ≤ f ⟨L.constraintReading a, h⟩

/-- The reading conditions for a selected set of constraints in a subgroup. -/
structure Palette.SubgroupSwitchReadings (p : Palette Qbar q) (L : Lettering q Γ)
    (selected : ℕ → Bool) (H : Subgroup Γ) (f : Quasimorphism H) (μ : ℝ) : Prop where
  constraint : ∀ j : Fin p.left.length,
    if selected j.val then L.ConstraintReadsAtLeastOn H f μ (p.left.get j)
    else L.ConstraintReadsTrivially (p.left.get j)
  structural : ∀ S ∈ p.right, L.ReadsTrivially S
  equalities : p.equalities = true → ∀ k : ℕ, 0 < k → L.ReadsTrivially (equality Qbar q k)

namespace Palette.SubgroupSwitchReadings

variable {p : Palette Qbar q} {L : Lettering q Γ} {selected : ℕ → Bool}
  {H : Subgroup Γ} [H.Normal] {f : Quasimorphism H} {μ : ℝ}
  (hs : p.SubgroupSwitchReadings L selected H f μ)
  (invariant : ∀ (t : Γ) (g : H),
    f ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = f g)

include hs invariant

theorem boundary_value_lower_bound (c : Code) (h : c.WellFormed p) (hp : c.IsPlane)
    (a : Fin c.edgeCount → Fin q) (supported : c.Supported L p a)
    (present : 0 < c.left.countP (selected ∘ Row.label)) :
    ∃ hb : c.boundaryReading L a ∈ H,
      (c.left.countP (selected ∘ Row.label) : ℝ) * μ -
        ((c.left.countP (selected ∘ Row.label) : ℝ) - 1) * f.defectBound ≤
          f ⟨c.boundaryReading L a, hb⟩ := by
  have left : ∀ r ∈ c.left, if selected r.label then
      ∀ g, IsConj (L.constraintReading (r.onPorts a)) g →
        ∃ x : H, H.subtype x = g ∧ μ ≤ f x
      else L.constraintReading (r.onPorts a) = 1 := by
    intro r hr
    obtain ⟨hlabel, harity⟩ := h.1 r hr
    have hfactor := supported.1 r hr
    change L.coefficient (r.listedTensor p.left) (r.onPorts a) ≠ 0 at hfactor
    have hread := hs.constraint ⟨r.label, hlabel⟩
    rw [← r.listedTensor_eq p.left hlabel harity] at hread
    by_cases choose : selected r.label
    · rw [ite_eq_left choose] at hread ⊢
      obtain ⟨hm, hpositive⟩ := hread _ hfactor
      intro g hconj
      obtain ⟨t, ht⟩ := isConj_iff.mp hconj
      refine ⟨⟨t * L.constraintReading (r.onPorts a) * t⁻¹,
        Subgroup.Normal.conj_mem inferInstance _ hm t⟩, ht, ?_⟩
      exact (invariant t ⟨_, hm⟩).symm ▸ hpositive
    · rw [ite_eq_right choose] at hread ⊢
      exact hread _ hfactor
  obtain ⟨factors, hprod, hlength, hval⟩ :=
    c.exists_degree_factors L p h hp a supported selected H.subtype (fun g => μ ≤ f g)
      left hs.structural hs.equalities
  have hne : factors ≠ [] := fun hnil => by simp [hnil, ← hlength] at present
  have hb : c.boundaryReading L a ∈ H := hprod ▸ factors.prod.property
  have hfactor : factors.prod = ⟨c.boundaryReading L a, hb⟩ := Subtype.ext hprod
  exact ⟨hb, by simpa only [hlength, hfactor] using f.le_prod_of_forall_le hne hval⟩

/-- The assumptions imply vanishing and a linear bound for the selected constraints. -/
theorem inert [H.FiniteIndex] (hf : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ) :
    p.Inert selected := by
  have nonzeroCount (c : Code) (i : ℕ) (hi : selected i) (contains : c.Contains i) :
      0 < c.left.countP (selected ∘ Row.label) := by
    obtain ⟨r, hr, rfl⟩ := contains
    exact List.countP_pos_iff.mpr ⟨r, hr, hi⟩
  constructor
  · intro i hi c hc hcontains
    by_contra nonzero
    obtain ⟨a, ha⟩ := c.exists_supported_of_holant_ne_zero L p hc.2.1 hc.1 nonzero
    have present := nonzeroCount c i hi hcontains
    obtain ⟨hb, lower⟩ := hs.boundary_value_lower_bound invariant c hc.2.1 hc.2.2 a ha present
    have one : (⟨c.boundaryReading L a, hb⟩ : H) = 1 := by
      apply Subtype.ext
      simp [Code.boundaryReading, Network.vertexReading, hc.1]
    rw [one, hf.map_one] at lower
    have pos : 0 < (c.left.countP (selected ∘ Row.label) : ℝ) * (μ - f.defectBound) :=
      mul_pos (Nat.cast_pos.mpr present) (sub_pos.mpr strict)
    linarith [f.defectBound_nonneg]
  · let letter : Fin q × Bool → Γ := fun ib => if ib.2 then (L.deg ib.1)⁻¹ else L.deg ib.1
    obtain ⟨C, hC, upper⟩ := Quasimorphism.exists_abs_word_bound H letter f hf
    refine ⟨C / (μ - f.defectBound), div_nonneg hC (sub_nonneg.mpr strict.le),
      fun c h hp x hne => ?_⟩
    by_cases present : 0 < c.left.countP (selected ∘ Row.label)
    · obtain ⟨a, ha⟩ := c.exists_supported_of_gadgetValue_ne_zero L p h x hne
      obtain ⟨hb, lower⟩ := hs.boundary_value_lower_bound invariant c h hp a ha present
      let word : List (Fin q × Bool) := c.legs.map fun dart => (a dart.1, !dart.2)
      have read : (word.map letter).prod = c.boundaryReading L a := by
        simp only [word, Code.boundaryReading, Network.vertexReading, List.map_map]
        rfl
      have hword := upper word (read.symm ▸ hb)
      have hwordValue : (⟨(word.map letter).prod, read.symm ▸ hb⟩ : H) =
          ⟨c.boundaryReading L a, hb⟩ := Subtype.ext read
      rw [hwordValue] at hword
      simp only [word, List.length_map] at hword
      rw [mul_comm, ← mul_div_assoc]
      apply (le_div_iff₀ (sub_pos.mpr strict)).mpr
      linarith [f.defectBound_nonneg, (le_abs_self _).trans hword]
    · simp only [Nat.eq_zero_of_not_pos present, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hC (sub_nonneg.mpr strict.le)) (Nat.cast_nonneg _)

end Palette.SubgroupSwitchReadings

end Undec
