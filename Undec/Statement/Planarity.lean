module

public import Undec.Statement.ClosedCode

/-! The closed-code Euler test agrees with the core Holant model. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant

open scoped Classical in
private theorem card_least_representatives {α : Type} [Fintype α]
    (s : Setoid α) (rank : α → ℕ) (hrank : Function.Injective rank)
    (r : α → α → Prop) (hr : ∀ a b, r a b ↔ s.r a b) :
    (Finset.univ.filter fun a => ∀ b, r a b → rank a ≤ rank b).card =
      Nat.card (Quotient s) := by
  classical
  let least := Finset.univ.filter fun a => ∀ b, r a b → rank a ≤ rank b
  have hleast (a : α) : a ∈ least ↔ ∀ b, s.r a b → rank a ≤ rank b := by
    simp [least, hr]
  let toClass (a : {a // a ∈ least}) : Quotient s := Quotient.mk s a.val
  have hinj : Function.Injective toClass := by
    intro a b hab
    have h : s.r a.val b.val := Quotient.exact hab
    apply Subtype.ext
    exact hrank (le_antisymm ((hleast a.val).mp a.property _ h)
      ((hleast b.val).mp b.property _ (s.symm h)))
  have hsurj : Function.Surjective toClass := by
    intro q
    induction q using Quotient.ind with
    | _ x =>
      let orbit := Finset.univ.filter (s.r x)
      have hnonempty : orbit.Nonempty := ⟨x, by simp [orbit]⟩
      obtain ⟨a, ha, hmin⟩ := orbit.exists_min_image rank hnonempty
      have hxa := (Finset.mem_filter.mp ha).2
      have hleastA : a ∈ least := by
        apply (hleast a).mpr
        intro b hab
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.trans hxa hab⟩)
      exact ⟨⟨a, hleastA⟩, Quotient.sound (s.symm hxa)⟩
  change least.card = Nat.card (Quotient s)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective toClass ⟨hinj, hsurj⟩)

private theorem sameOrbit_iff {α : Type} [Finite α] (p : Equiv.Perm α) (x y : α) :
    Statement.SameOrbit p x y ↔ MulAction.orbitRel (Subgroup.closure {p}) α x y := by
  rw [← Subgroup.zpowers_eq_closure, MulAction.orbitRel_apply,
    MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmem : p ^ n ∈ Subgroup.zpowers p :=
      Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), zpow_natCast p n⟩
    refine ⟨⟨p ^ n, hmem⟩, ?_⟩
    change (p ^ n) x = y
    simpa only [Equiv.Perm.iterate_eq_pow] using hn
  · rintro ⟨⟨g, hg⟩, h⟩
    change g x = y at h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    obtain ⟨k, hk⟩ := (show p.SameCycle x y from ⟨n, h⟩).exists_nat_pow_eq
    exact ⟨k, by simpa only [Equiv.Perm.iterate_eq_pow] using hk⟩

theorem holant_orbitCount_eq (c : Statement.RawCode) (p : Equiv.Perm (Statement.Dart c)) :
    Statement.orbitCount c p = orbitCount {p} :=
  card_least_representatives _ _ Statement.dartRank_injective _
    (sameOrbit_iff p)

private theorem adjacent_symm (c : Statement.RawCode) (p : Equiv.Perm (Statement.Dart c)) :
    Std.Symm (Statement.Adjacent c p) where
  symm x y h := by
    rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl (p.symm_apply_apply x).symm)
    · exact Or.inl (p.apply_symm_apply x).symm
    · exact Or.inr (Or.inr ((Statement.flipPerm c).left_inv x).symm)

private theorem sameComponent_iff (c : Statement.RawCode) (p : Equiv.Perm (Statement.Dart c))
    (x y : Statement.Dart c) :
    Statement.SameComponent c p x y ↔
      MulAction.orbitRel (Subgroup.closure {p, Statement.flipPerm c}) (Statement.Dart c) x y := by
  let G := Subgroup.closure ({p, Statement.flipPerm c} : Set (Equiv.Perm (Statement.Dart c)))
  have hp : p ∈ G := Subgroup.subset_closure (by simp)
  have hf : Statement.flipPerm c ∈ G := Subgroup.subset_closure (by simp)
  change Statement.SameComponent c p x y ↔ x ∈ MulAction.orbit G y
  rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, one_smul _ _⟩
    | @tail a b _ hab ih =>
      obtain ⟨u, hu⟩ := ih
      have step : ∃ v : G, v • a = b := by
        rcases hab with rfl | rfl | rfl
        · exact ⟨⟨p, hp⟩, rfl⟩
        · exact ⟨⟨p⁻¹, G.inv_mem hp⟩, rfl⟩
        · exact ⟨⟨Statement.flipPerm c, hf⟩, rfl⟩
      obtain ⟨v, hv⟩ := step
      exact ⟨v * u, by rw [mul_smul, hu, hv]⟩
  · rintro ⟨⟨g, hg⟩, heq⟩
    change g x = y at heq
    subst y
    let _ := adjacent_symm c p
    have hmul : ∀ a, Statement.SameComponent c p a (g a) := by
      refine Subgroup.closure_induction
        (p := fun u _ => ∀ a, Statement.SameComponent c p a (u a)) ?_ ?_ ?_ ?_ hg
      · intro u hu a
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact Relation.ReflTransGen.single (Or.inl rfl)
        · exact Relation.ReflTransGen.single (Or.inr (Or.inr rfl))
      · intro a
        exact Relation.ReflTransGen.refl
      · intro u v _ _ hu hv a
        exact (hv a).trans (hu (v a))
      · intro u _ hu a
        have h := hu (u⁻¹ a)
        have hi : u (u⁻¹ a) = a := u.apply_symm_apply a
        rw [hi] at h
        change Relation.ReflTransGen (Statement.Adjacent c p) a (u⁻¹ a)
        exact symm (show Relation.ReflTransGen (Statement.Adjacent c p) (u⁻¹ a) a from h)
    exact hmul x

theorem holant_componentCount_eq (c : Statement.RawCode) (p : Equiv.Perm (Statement.Dart c)) :
    Statement.componentCount c p = orbitCount {p, Statement.flipPerm c} :=
  card_least_representatives _ _ Statement.dartRank_injective _
    (sameComponent_iff c p)

@[simp] theorem Code.flipPerm_toHolant (c : Code) : Statement.flipPerm c.toHolant = flipPerm c := by
  apply Equiv.ext
  rintro ⟨edge, side⟩
  cases side <;> rfl

private theorem rotationMatches_toHolant_iff (c : Code) (hc : c.legs = [])
    (p : Equiv.Perm (Dart c)) : Statement.RotationMatches c.toHolant p ↔ RotationMatches c p := by
  have side (rows : List (Row c.edgeCount)) (b : Bool) :
      (∀ row ∈ rows.map Row.toHolant, ∀ i : Fin row.ports.length,
        p (row.ports.get i, b) = (row.nextPort i, b)) ↔
      ∀ row ∈ rows, ∀ i : Fin row.ports.length,
        p (row.ports.get i, b) = (cyclicNext row.ports i, b) := by
    constructor
    · intro h row hm i
      exact h row.toHolant (List.mem_map_of_mem hm) i
    · intro h row hm i
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact h r hr i
  unfold Statement.RotationMatches RotationMatches
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨(side c.left false).mp hl, (side c.right true).mp hr,
      fun i => Fin.elim0 (i.cast (by simp [hc]))⟩
  · rintro ⟨hl, hr, _⟩
    exact ⟨(side c.left false).mpr hl, (side c.right true).mpr hr⟩

theorem Code.isPlane_toHolant_iff (c : Code) (hc : c.legs = []) :
    c.toHolant.IsPlane ↔ c.IsPlane := by
  have hv : Statement.activeVertexCount c.toHolant = c.vertexCount := by
    simp [Statement.activeVertexCount, Code.toHolant, Code.vertexCount, hc, List.filter_map,
      Row.toHolant, Function.comp_def]
  unfold Statement.RawCode.IsPlane Code.IsPlane
  refine exists_congr fun p => and_congr (rotationMatches_toHolant_iff c hc p) ?_
  simp only [hv, holant_orbitCount_eq, holant_componentCount_eq, Statement.facePerm, c.flipPerm_toHolant]
  rfl

end Undec
