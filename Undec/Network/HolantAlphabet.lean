module

public import Undec.Network.AlphabetPairing
public import Undec.Group.HNN.ThreeInvolutionFactors

/-! The free-product quotient associated to a binary-equality grading. -/

@[expose] public section

namespace Undec

section Involutions

variable {A : Type*} [Fintype A] (flip : A → A) (order : A ≃ Fin (Fintype.card A))

private abbrev Representatives := {x : A // order x < order (flip x)}
private abbrev FixedPoints := {x : A // flip x = x}

private noncomputable def involutionDecomposition (hf : Function.Involutive flip) :
    A ≃ FixedPoints flip ⊕ Representatives flip order × Bool := by
  classical
  refine
    { toFun := fun x =>
        if lo : order x < order (flip x) then .inr (⟨x, lo⟩, false)
        else if hi : order (flip x) < order x then
          .inr (⟨flip x, (hf x).symm ▸ hi⟩, true)
        else .inl ⟨x, order.injective (by omega)⟩
      invFun := fun y => match y with
        | .inl x => x.val
        | .inr (x, false) => x.val
        | .inr (x, true) => flip x.val
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    dsimp only
    split_ifs <;> simp [hf x]
  · rintro (⟨x, hx⟩ | ⟨⟨x, hx⟩, b⟩)
    · simp [hx]
    · cases b
      · simp [hx]
      · simp [hf x, hx, hx.le]

end Involutions

private def integerPowers {Γ : Type*} [Group Γ] (g : Γ) : Multiplicative ℤ →* Γ where
  toFun k := g ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

private def generatorsHom {Γ : Type} [Group Γ] {i j : ℕ}
    (pair : Fin i → Γ) (fixed : Fin j → Γ) (sq : ∀ k, fixed k * fixed k = 1) :
    Monoid.CoprodI (cyclicFactors i j) →* Γ :=
  Monoid.CoprodI.lift fun
    | .inl k => integerPowers (pair k)
    | .inr k => TwoLetters.involutionHom (fixed k) (sq k)

private theorem pair_mem_generatorsRange {Γ : Type} [Group Γ] {i j : ℕ}
    (pair : Fin i → Γ) (fixed : Fin j → Γ) (sq : ∀ k, fixed k * fixed k = 1) (k : Fin i) :
    pair k ∈ (generatorsHom pair fixed sq).range :=
  ⟨Monoid.CoprodI.of (i := Sum.inl k) (Multiplicative.ofAdd (1 : ℤ)),
    (Monoid.CoprodI.lift_of _ _).trans (zpow_one (pair k))⟩

private theorem fixed_mem_generatorsRange {Γ : Type} [Group Γ] {i j : ℕ}
    (pair : Fin i → Γ) (fixed : Fin j → Γ) (sq : ∀ k, fixed k * fixed k = 1) (k : Fin j) :
    fixed k ∈ (generatorsHom pair fixed sq).range :=
  ⟨Monoid.CoprodI.of (i := Sum.inr k) Stems.marker,
    (Monoid.CoprodI.lift_of _ _).trans (TwoLetters.involutionHom_marker (fixed k) (sq k))⟩

/-- Inversion orbits of the degrees yield involutory generators at cost one
and other generators at cost two. -/
theorem Lettering.holant_generators {q : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ)
    (generates : Subgroup.closure (Set.range L.deg) = ⊤) (grades : L.Grades .holant) :
    ∃ i j : ℕ, 2 * i + j ≤ q ∧
      ∃ (pairs : Fin i → Γ) (fixed : Fin j → Γ), (∀ k, fixed k * fixed k = 1) ∧
        Subgroup.closure (Set.range pairs ∪ Set.range fixed) = ⊤ := by
  classical
  let D := {g : Γ // g ∈ Set.range L.deg}
  let : Fintype D := (Set.finite_range L.deg).fintype
  let rank := Fintype.equivFin D
  let flip (x : D) : D := ⟨x.val⁻¹, by
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := L.exists_inverse_degree grades i
    exact ⟨j, hi ▸ hj⟩⟩
  have hf : Function.Involutive flip := fun x => Subtype.ext (inv_inv x.val)
  let e := involutionDecomposition flip rank hf
  let i := Fintype.card (Representatives flip rank)
  let j := Fintype.card (FixedPoints flip)
  let pairIndex := Fintype.equivFin (Representatives flip rank)
  let fixedIndex := Fintype.equivFin (FixedPoints flip)
  let pairs (k : Fin i) : Γ := (pairIndex.symm k).val.val
  let fixed (k : Fin j) : Γ := (fixedIndex.symm k).val.val
  have square : ∀ k, fixed k * fixed k = 1 := by
    intro k
    have heq : (fixed k)⁻¹ = fixed k := congrArg Subtype.val (fixedIndex.symm k).property
    calc
      fixed k * fixed k = (fixed k)⁻¹ * fixed k :=
        congrArg (fun x => x * fixed k) heq.symm
      _ = 1 := inv_mul_cancel _
  have count : Fintype.card D = j + i * 2 := by
    have count := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_prod, i, j] using count
  have least : Fintype.card D ≤ q := by
    have onto : Function.Surjective (fun k : Fin q => (⟨L.deg k, ⟨k, rfl⟩⟩ : D)) := by
      rintro ⟨x, k, rfl⟩
      exact ⟨k, rfl⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ onto
  refine ⟨i, j, by omega, pairs, fixed, square, ?_⟩
  apply top_unique
  rw [← generates]
  rw [Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  let x : D := ⟨L.deg k, ⟨k, rfl⟩⟩
  have he := e.symm_apply_apply x
  change x.val ∈ _
  rw [← he]
  cases e x with
  | inl y =>
    change y.val.val ∈ _
    have eq : fixed (fixedIndex y) = y.val.val := congrArg (fun z => z.val.val) (fixedIndex.symm_apply_apply y)
    exact Subgroup.subset_closure (Or.inr ⟨fixedIndex y, eq⟩)
  | inr y =>
    obtain ⟨rep, side⟩ := y
    have eq : pairs (pairIndex rep) = rep.val.val :=
      congrArg (fun z => z.val.val) (pairIndex.symm_apply_apply rep)
    have hm : rep.val.val ∈ Subgroup.closure (Set.range pairs ∪ Set.range fixed) :=
      Subgroup.subset_closure (Or.inl ⟨pairIndex rep, eq⟩)
    cases side
    · exact hm
    · exact Subgroup.inv_mem _ hm

/-- Binary-equality gradings yield free-product quotients with the stated letter budget. -/
theorem holantAlphabet (q : ℕ) (Γ : Type) [Group Γ] (h : Occurs .holant q Γ) :
    ∃ i j : ℕ, 2 * i + j ≤ q ∧
      ∃ f : Monoid.CoprodI (cyclicFactors i j) →* Γ, Function.Surjective f := by
  obtain ⟨L, generates, grades⟩ := h
  obtain ⟨i, j, bound, pairs, fixed, square, closure⟩ := L.holant_generators generates grades
  refine ⟨i, j, bound, generatorsHom pairs fixed square, MonoidHom.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← closure, Subgroup.closure_le]
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact pair_mem_generatorsRange pairs fixed square k
  · exact fixed_mem_generatorsRange pairs fixed square k

end Undec
