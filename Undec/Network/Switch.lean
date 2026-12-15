module

public import Undec.Group.Quasimorphism
public import Undec.Network.Expansion
public import Undec.Network.Pictures

/-! The oriented switch lemma. -/

@[expose] public section

namespace Undec

open Network (ConjugateProduct vertexReading)

variable {q : ℕ} {Γ : Type} [Group Γ]

namespace Lettering

variable (L : Lettering q Γ)

/-- The ordered product read at the constraint end of a tuple of letters. -/
def constraintReading {n : ℕ} (a : Fin n → Fin q) : Γ :=
  (List.ofFn fun j => L.deg (a j)).prod

/-- The configurations supported by a constraint tensor read the identity. -/
def ConstraintReadsTrivially (S : Signature Qbar q) : Prop :=
  ∀ a, L.coefficient S a ≠ 0 → L.constraintReading a = 1

/-- Every supported constraint reading has quasimorphism value at least `μ`. -/
def ConstraintReadsAtLeast (f : Quasimorphism Γ) (μ : ℝ) (S : Signature Qbar q) : Prop :=
  ∀ a, L.coefficient S a ≠ 0 → μ ≤ f (L.constraintReading a)

end Lettering

/-- The switch occupies one constraint label. All other constraints and all
structural tensors have trivial readings. -/
structure Palette.SwitchReadings (p : Palette Qbar q) (L : Lettering q Γ) (index : ℕ)
    (f : Quasimorphism Γ) (μ : ℝ) : Prop where
  switch : ∀ j : Fin p.left.length, j.val = index → L.ConstraintReadsAtLeast f μ (p.left.get j)
  background : ∀ j : Fin p.left.length, j.val ≠ index → L.ConstraintReadsTrivially (p.left.get j)
  structural : ∀ S ∈ p.right, L.ReadsTrivially S
  equalities : p.equalities = true → ∀ k : ℕ, 0 < k → L.ReadsTrivially (equality Qbar q k)

namespace Code

variable (c : Code) (L : Lettering q Γ) (p : Palette Qbar q)

/-- Label each end of an assigned edge by its degree or inverse degree. -/
def degreeLabel (a : Fin c.edgeCount → Fin q) (dart : Dart c) : Γ :=
  if dart.2 then (L.deg (a dart.1))⁻¹ else L.deg (a dart.1)

theorem degreeLabel_flip (a : Fin c.edgeCount → Fin q) (dart : Dart c) :
    c.degreeLabel L a (flipPerm c dart) = (c.degreeLabel L a dart)⁻¹ := by
  rcases dart with ⟨e, side⟩
  cases side <;> simp [degreeLabel, flipPerm]

/-- Read the labels at the internal ends of the dangling edges in boundary order. -/
def boundaryReading (a : Fin c.edgeCount → Fin q) : Γ :=
  vertexReading (c.degreeLabel L a ∘ flipPerm c) c.legs

theorem degreeLabel_pictures (h : c.WellFormed p) (hp : c.IsPlane) (a : Fin c.edgeCount → Fin q) :
    ConjugateProduct (c.vertexReadings (c.degreeLabel L a)) (c.boundaryReading L a) :=
  c.pictures h hp _ (c.degreeLabel_flip L a)

/-- The number of occurrences of the designated constraint. -/
def switchCount (index : ℕ) : ℕ := c.left.countP fun r => decide (r.label = index)

theorem switchCount_pos_iff (index : ℕ) : 0 < c.switchCount index ↔ c.Contains index := by
  simp [switchCount, Code.Contains, List.countP_pos_iff]

private theorem port_word {A : Type*} (r : Row c.edgeCount) (g : Fin c.edgeCount → A) :
    (List.ofFn fun j => g (r.ports.get j)) = r.ports.map g := by
  simpa only [List.ofFn_get, Function.comp_def] using
    (List.map_ofFn (f := r.ports.get) (g := g)).symm

private def taggedReading (a : Fin c.edgeCount → Fin q) (v : Row c.edgeCount × Bool) : Γ :=
  vertexReading (c.degreeLabel L a) (v.1.ports.map fun e => (e, v.2))

private theorem taggedReading_left (a : Fin c.edgeCount → Fin q) (r : Row c.edgeCount) :
    c.taggedReading L a (r, false) = L.constraintReading (r.onPorts a) := by
  simp only [taggedReading, vertexReading, List.map_map, Function.comp_def, degreeLabel,
    Bool.false_eq_true, ite_false, Lettering.constraintReading, Row.onPorts]
  exact congrArg List.prod (c.port_word r (fun e => L.deg (a e))).symm

private theorem taggedReading_right (a : Fin c.edgeCount → Fin q) (r : Row c.edgeCount) :
    c.taggedReading L a (r, true) = (List.ofFn fun j => (L.deg (r.onPorts a j))⁻¹).prod := by
  simp only [taggedReading, vertexReading, List.map_map, Function.comp_def, degreeLabel, ite_true,
    Row.onPorts]
  rw [c.port_word r (fun edge => (L.deg (a edge))⁻¹)]

private theorem structuralReading_eq_one (h : c.WellFormed p)
    (structural : ∀ S ∈ p.right, L.ReadsTrivially S)
    (equalities : p.equalities = true → ∀ k : ℕ, 0 < k → L.ReadsTrivially (equality Qbar q k))
    (a : Fin c.edgeCount → Fin q) (supported : c.Supported L p a)
    (r : Row c.edgeCount) (hr : r ∈ c.right) : c.taggedReading L a (r, true) = 1 := by
  have htrivial : L.ReadsTrivially (r.structuralTensor p) := by
    rcases h.2.1 r hr with ⟨hlabel, harity⟩ | ⟨hmode, hlabel, hports⟩
    · rw [r.structuralTensor_eq_listed p hlabel, r.listedTensor_eq _ hlabel harity]
      exact structural _ (List.get_mem _ _)
    · rw [r.structuralTensor_eq_equality p ⟨hmode, hlabel⟩]
      exact equalities hmode _ (List.length_pos_iff.mpr hports)
  rw [c.taggedReading_right L a r]
  exact htrivial (r.onPorts a) (supported.2 r hr)

/-- Remove the factors with trivial readings and lift the others through the given
homomorphism, retaining one factor for each selected vertex. -/
private theorem keep_switchFactors {ι B : Type*} [Group B]
    (embed : B →* Γ) (good : B → Prop) (selected : ι → Bool) (reading : ι → Γ)
    {order : List ι} {factors : List Γ}
    (terms : List.Forall₂ (fun v g => IsConj (reading v) g) order factors)
    (localRead : ∀ v ∈ order, if selected v then
      ∀ g, IsConj (reading v) g → ∃ x, embed x = g ∧ good x else reading v = 1) :
    ∃ kept : List B, embed kept.prod = factors.prod ∧
      kept.length = order.countP selected ∧ ∀ g ∈ kept, good g := by
  induction terms with
  | nil => exact ⟨[], map_one _, rfl, by simp⟩
  | @cons v g order factors hconj _ ih =>
    obtain ⟨rest, hprod, hcount, hall⟩ := ih (fun x hx => localRead x (List.mem_cons_of_mem v hx))
    have hv := localRead v (List.mem_cons_self ..)
    by_cases hsel : selected v
    · rw [ite_eq_left hsel] at hv
      obtain ⟨x, hx, hxgood⟩ := hv g hconj
      refine ⟨x :: rest, by simp [hx, hprod], by simp [hsel, hcount], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxgood
      · exact hall y hy
    · obtain ⟨t, ht⟩ := isConj_iff.mp hconj
      have hunit : reading v = 1 := by simpa only [ite_eq_right hsel] using hv
      have hg : g = 1 := by rw [← ht, hunit, mul_one, mul_inv_cancel]
      exact ⟨rest, by simp [hg, hprod], by simpa [hsel, List.countP_cons] using hcount, hall⟩

/-- Use pictures to read the boundary as a product of lifted contributions of
the selected vertices. Structural vertices contribute only the identity. -/
theorem exists_degree_factors {B : Type*} [Group B]
    (h : c.WellFormed p) (hp : c.IsPlane) (a : Fin c.edgeCount → Fin q)
    (supported : c.Supported L p a) (selected : ℕ → Bool) (embed : B →* Γ) (good : B → Prop)
    (left : ∀ r ∈ c.left, if selected r.label then
      ∀ g, IsConj (L.constraintReading (r.onPorts a)) g → ∃ x, embed x = g ∧ good x
      else L.constraintReading (r.onPorts a) = 1)
    (structural : ∀ S ∈ p.right, L.ReadsTrivially S)
    (equalities : p.equalities = true → ∀ k : ℕ, 0 < k → L.ReadsTrivially (equality Qbar q k)) :
    ∃ factors : List B, embed factors.prod = c.boundaryReading L a ∧
      factors.length = c.left.countP (selected ∘ Row.label) ∧ ∀ g ∈ factors, good g := by
  let vertices := c.left.map (fun r => (r, false)) ++ c.right.map (fun r => (r, true))
  let chosen : Row c.edgeCount × Bool → Bool := fun v => !v.2 && selected v.1.label
  have readEq : c.vertexReadings (c.degreeLabel L a) =
      vertices.map (c.taggedReading L a) := by
    simp only [vertexReadings, vertexDartRows, vertices, List.map_append, List.map_map]
    rfl
  have readings := c.degreeLabel_pictures L p h hp a
  rw [readEq] at readings
  obtain ⟨order, horder, factors, hterms, hproduct⟩ :=
    readings.ordered (c.taggedReading L a) vertices
  have localRead : ∀ v ∈ order, if chosen v then
      ∀ g, IsConj (c.taggedReading L a v) g → ∃ x, embed x = g ∧ good x
      else c.taggedReading L a v = 1 := by
    intro v hv
    have hm := horder.mem_iff.mp hv
    rcases List.mem_append.mp hm with hl | hr
    · obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hl
      simpa [chosen, c.taggedReading_left L a r] using left r hrow
    · obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hr
      simpa [chosen] using c.structuralReading_eq_one L p h structural equalities a supported r hrow
  obtain ⟨kept, hprod, hlength, hall⟩ :=
    keep_switchFactors embed good chosen (c.taggedReading L a) hterms localRead
  refine ⟨kept, hprod.trans hproduct, ?_, hall⟩
  rw [hlength, horder.countP_eq]
  simp [vertices, chosen, List.countP_append, List.countP_map, Function.comp_def]

theorem switch_value_lower_bound (h : c.WellFormed p) (hp : c.IsPlane)
    {index : ℕ} {f : Quasimorphism Γ} {μ : ℝ} (hf : Quasimorphism.Homogeneous f)
    (hs : p.SwitchReadings L index f μ) (a : Fin c.edgeCount → Fin q)
    (supported : c.Supported L p a) (present : 0 < c.switchCount index) :
    (c.switchCount index : ℝ) * μ - ((c.switchCount index : ℝ) - 1) * f.defectBound ≤
      f (c.boundaryReading L a) := by
  let selected : ℕ → Bool := fun i => decide (i = index)
  have left : ∀ r ∈ c.left, if selected r.label then
      ∀ g, IsConj (L.constraintReading (r.onPorts a)) g →
        ∃ x, MonoidHom.id Γ x = g ∧ μ ≤ f x
      else L.constraintReading (r.onPorts a) = 1 := by
    intro r hr
    obtain ⟨hlabel, harity⟩ := h.1 r hr
    have hfactor := supported.1 r hr
    change L.coefficient (r.listedTensor p.left) (r.onPorts a) ≠ 0 at hfactor
    by_cases hi : r.label = index
    · simp only [selected, hi, decide_true, ite_true]
      have hread : L.ConstraintReadsAtLeast f μ (r.listedTensor p.left) := by
        rw [r.listedTensor_eq p.left hlabel harity]
        exact hs.switch ⟨r.label, hlabel⟩ hi
      intro g hconj
      obtain ⟨t, ht⟩ := isConj_iff.mp hconj
      refine ⟨g, rfl, ?_⟩
      rw [← ht, f.map_conj hf]
      exact hread _ hfactor
    · have hread : L.ConstraintReadsTrivially (r.listedTensor p.left) := by
        rw [r.listedTensor_eq p.left hlabel harity]
        exact hs.background ⟨r.label, hlabel⟩ hi
      simpa [selected, hi] using hread _ hfactor
  obtain ⟨factors, hprod, hlength, hval⟩ :=
    c.exists_degree_factors L p h hp a supported selected (MonoidHom.id Γ) (fun g => μ ≤ f g)
      left hs.structural hs.equalities
  change factors.prod = _ at hprod
  change factors.length = c.switchCount index at hlength
  have hne : factors ≠ [] := fun hnil => by simp [hnil, ← hlength] at present
  simpa only [hlength, hprod] using f.le_prod_of_forall_le hne hval

theorem abs_boundaryReading_le {f : Quasimorphism Γ} (hf : Quasimorphism.Homogeneous f)
    {γ : ℝ} (degreeBound : ∀ i : Fin q, |f (L.deg i)| ≤ γ)
    (a : Fin c.edgeCount → Fin q) :
    |f (c.boundaryReading L a)| ≤ (c.legs.length : ℝ) * (γ + f.defectBound) := by
  unfold boundaryReading vertexReading
  by_cases hz : c.legs = []
  · simp [hz, hf.map_one]
  have hne : c.legs.map (c.degreeLabel L a ∘ flipPerm c) ≠ [] := by simpa using hz
  have hbound : ∀ g ∈ c.legs.map (c.degreeLabel L a ∘ flipPerm c), |f g| ≤ γ := by
    intro g hg
    obtain ⟨⟨e, side⟩, _, rfl⟩ := List.mem_map.mp hg
    cases side
    · change |f (L.deg (a e))⁻¹| ≤ γ
      rw [hf.antisymmetric, abs_neg]
      exact degreeBound (a e)
    · exact degreeBound (a e)
  have e := f.abs_prod_le_of_forall_abs_le hne hbound
  simp only [List.length_map] at e
  linarith [f.defectBound_nonneg]

end Code

namespace Palette.SwitchReadings

variable {p : Palette Qbar q} {L : Lettering q Γ} {index : ℕ}
  {f : Quasimorphism Γ} {μ : ℝ} (hs : p.SwitchReadings L index f μ)

include hs

/-- The switch vanishes in every closed plane network. -/
theorem vanishes (hf : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ) :
    p.Vanishes index := by
  intro c hc hcontains
  by_contra hne
  obtain ⟨a, ha⟩ := c.exists_supported_of_holant_ne_zero L p hc.2.1 hc.1 hne
  have count := (c.switchCount_pos_iff index).mpr hcontains
  have lower := c.switch_value_lower_bound L p hc.2.1 hc.2.2 hf hs a ha count
  have pos : 0 < (c.switchCount index : ℝ) * (μ - f.defectBound) :=
    mul_pos (Nat.cast_pos.mpr count) (sub_pos.mpr strict)
  simp only [Code.boundaryReading, vertexReading, hc.1, List.map_nil, List.prod_nil, hf.map_one] at lower
  linarith [f.defectBound_nonneg]

/-- The number of copies of the switch in a nonzero gadget is bounded linearly by its boundary. -/
theorem copies_le (hf : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ)
    {γ : ℝ} (hγ : 0 ≤ γ) (degreeBound : ∀ i : Fin q, |f (L.deg i)| ≤ γ)
    (c : Code) (h : c.WellFormed p) (hp : c.IsPlane)
    (x : Fin c.legs.length → Fin q) (hne : gadgetValue p c x ≠ 0) :
    (c.switchCount index : ℝ) ≤ ((γ + f.defectBound) * c.legs.length) / (μ - f.defectBound) := by
  apply (le_div_iff₀ (sub_pos.mpr strict)).mpr
  by_cases hcount : 0 < c.switchCount index
  · obtain ⟨a, ha⟩ := c.exists_supported_of_gadgetValue_ne_zero L p h x hne
    have lower := c.switch_value_lower_bound L p h hp hf hs a ha hcount
    have upper := (le_abs_self _).trans (c.abs_boundaryReading_le L hf degreeBound a)
    linarith [f.defectBound_nonneg]
  · simp [Nat.eq_zero_of_not_pos hcount]
    exact mul_nonneg (add_nonneg hγ f.defectBound_nonneg) (Nat.cast_nonneg _)

end Palette.SwitchReadings

end Undec
