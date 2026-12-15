module

public import Undec.Network.SelectorRotation
public import Undec.Network.SelectorSubstitution

/-! Close one or two selecting pairs by binary equalities, leaving the four loop ports. -/

@[expose] public section

namespace Undec.Network.EqualitySelectorClosure

open Undec.Core.Holant.Source
open scoped BigOperators

local notation:max "selectingPorts" k:arg =>
  [Fin.natAdd 4 (finProdFinEquiv (k, (1 : Fin 2))), Fin.natAdd 4 (finProdFinEquiv (k, (0 : Fin 2)))]

/-- A selector with each consecutive hidden pair joined to its own equality vertex. -/
def code (pairs label equalityLabel : ℕ) : Undec.Code where
  edgeCount := 4 + pairs * 2
  left := [⟨label, List.finRange (4 + pairs * 2)⟩]
  right := (List.finRange pairs).map fun k => ⟨equalityLabel, selectingPorts k⟩
  legs := (List.finRange 4).map fun i => (Fin.castAdd (pairs * 2) i, true)

@[simp] theorem width (pairs i j : ℕ) : (code pairs i j).legs.length = 4 := rfl

@[simp] theorem side (pairs i j : ℕ) (k : Fin (code pairs i j).legs.length) :
    ((code pairs i j).legs.get k).2 = true := by
  fin_cases k <;> rfl

private def rightRotation (pairs : ℕ) : Equiv.Perm (Fin (4 + pairs * 2)) :=
  let tail := finProdFinEquiv.permCongr (Equiv.prodCongr (Equiv.refl (Fin pairs)) Fin.revPerm)
  (finSumFinEquiv.symm.trans (Equiv.Perm.sumCongr (finRotate 4).symm tail)).trans finSumFinEquiv

private def rotation (pairs : ℕ) : Equiv.Perm (Fin (4 + pairs * 2) × Bool) :=
  sideRotation (finRotate _) (rightRotation pairs)

private theorem matchRotationZero {pairs : ℕ} (h : pairs = 1 ∨ pairs = 2) :
    Undec.RotationMatches (code pairs 0 0) (rotation pairs) := by
  rcases h with rfl | rfl <;> (
    refine ⟨?_, ?_, ?_⟩
    · intro row hr
      obtain rfl := List.mem_singleton.mp hr
      intro t
      fin_cases t <;> decide
    · intro row hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      fin_cases k <;> intro t <;> fin_cases t <;> decide
    · intro t
      fin_cases t <;> rfl)

private theorem matchRotation {pairs : ℕ} (h : pairs = 1 ∨ pairs = 2) (i j : ℕ) :
    Undec.RotationMatches (code pairs i j) (rotation pairs) := by
  have hr := matchRotationZero h
  refine ⟨?_, ?_, hr.2.2⟩
  · intro row hrow
    obtain rfl := List.mem_singleton.mp hrow
    exact hr.1 ⟨0, List.finRange _⟩ List.mem_cons_self
  · intro row hrow
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hrow
    exact hr.2.1 ⟨0, selectingPorts k⟩ (List.mem_map_of_mem hk)

private theorem oneClosingMap :
    (Undec.Core.Holant.Bridge.toMapCode (code 1 0 0).toHolant (rotation 1)).IsPlanar := by
  let c := code 1 0 0
  let base := fullBundleMap c
  let first := c.dartNumber ((0 : Fin 6), true)
  let second := c.dartNumber ((4 : Fin 6), true)
  have hbase := fullBundleMap_planar c
  have hsame := fullBundleMap_sameRight c (0 : Fin 6) (4 : Fin 6)
  have hcut := base.joinVertexCorners_isPlanar_of_sameVertex hbase first second hsame
  have rot : ∀ d : Fin 12, ((fullBundleMap (code 1 0 0)).joinVertexCorners (1 : Fin 12) (9 : Fin 12)).rotation d =
      (Undec.Core.Holant.Bridge.toMapCode (code 1 0 0).toHolant (rotation 1)).rotation d := by
    intro d
    fin_cases d <;> apply Fin.ext <;> decide
  have he : base.joinVertexCorners first second =
      Undec.Core.Holant.Bridge.toMapCode c.toHolant (rotation 1) := by
    exact mapCode_eq_of_tables (funext rot) rfl
  exact he ▸ hcut

private theorem twoClosingMap :
    (Undec.Core.Holant.Bridge.toMapCode (code 2 0 0).toHolant (rotation 2)).IsPlanar := by
  let c := code 2 0 0
  let base := fullBundleMap c
  let first := c.dartNumber ((0 : Fin 8), true)
  let second := c.dartNumber ((4 : Fin 8), true)
  let third := c.dartNumber ((6 : Fin 8), true)
  have hbase := fullBundleMap_planar c
  have hsame := fullBundleMap_sameRight c (0 : Fin 8) (4 : Fin 8)
  let cut := base.joinVertexCorners first second
  have hcut := base.joinVertexCorners_isPlanar_of_sameVertex hbase first second hsame
  have hreach : cut.rotation (cut.rotation second) = third := by
    change (let k := (fullBundleMap (code 2 0 0)).joinVertexCorners (1 : Fin 16) (9 : Fin 16)
      k.rotation (k.rotation (9 : Fin 16))) = (13 : Fin 16)
    apply Fin.ext
    decide
  have hsame' : (cut.rotationPermutation hcut.1).SameCycle (cut.rotation second) (cut.rotation third) := by
    refine ⟨2, ?_⟩
    change ((cut.rotationPermutation hcut.1) ^ ((2 : ℕ) : ℤ)) (cut.rotation second) = _
    rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, MapCode.rotationPermutation_apply,
      MapCode.rotationPermutation_apply, hreach]
  have hclose := cut.joinVertexCorners_isPlanar_of_sameVertex hcut second third hsame'
  have rot : ∀ d : Fin 16,
      (((fullBundleMap (code 2 0 0)).joinVertexCorners (1 : Fin 16) (9 : Fin 16)).joinVertexCorners
        (9 : Fin 16) (13 : Fin 16)).rotation d =
      (Undec.Core.Holant.Bridge.toMapCode (code 2 0 0).toHolant (rotation 2)).rotation d := by
    intro d
    fin_cases d <;> apply Fin.ext <;> decide
  have he : cut.joinVertexCorners second third =
      Undec.Core.Holant.Bridge.toMapCode c.toHolant (rotation 2) := by
    exact mapCode_eq_of_tables (funext rot) rfl
  exact he ▸ hclose

/-- Both selecting-pair layouts are plane, with the data boundary in its specified order. -/
theorem isPlane {pairs : ℕ} (h : pairs = 1 ∨ pairs = 2) {K : Type} {q : ℕ} {p : Palette K q}
    {i j : ℕ} (hw : (code pairs i j).WellFormed p) : (code pairs i j).IsPlane := by
  let c := code pairs i j
  have hr : c.canonicalRotation hw = rotation pairs :=
    (c.rotationMatches_unique hw (rotation pairs) (matchRotation h i j)).symm
  apply (c.isPlane_iff_toMapCode hw).mpr
  change (Undec.Core.Holant.Bridge.toMapCode c.toHolant (c.canonicalRotation hw)).IsPlanar
  rw [hr]
  rcases h with rfl | rfl
  · exact oneClosingMap
  · exact twoClosingMap

private theorem incidence {pairs : ℕ} (h : pairs = 1 ∨ pairs = 2) (e : Fin (4 + pairs * 2)) :
    (sidePorts (code pairs 0 0).left).count e + (code pairs 0 0).legs.count (e, false) = 1 ∧
    (sidePorts (code pairs 0 0).right).count e + (code pairs 0 0).legs.count (e, true) = 1 ∧
    (code pairs 0 0).legs.count (e, false) + (code pairs 0 0).legs.count (e, true) ≤ 1 := by
  rcases h with rfl | rfl <;> fin_cases e <;> decide

/-- Selector arity and the listed binary equality give the required palette labels. -/
theorem wellFormed {K : Type} [Zero K] [One K] {q pairs : ℕ} (h : pairs = 1 ∨ pairs = 2)
    (p : Palette K q) (i : Fin p.left.length) (j : Fin p.right.length)
    (hi : (p.left.get i).arity = 4 + pairs * 2) (hj : p.right.get j = equality K q 2) :
    (code pairs i.val j.val).WellFormed p := by
  refine ⟨?_, ?_, ?_⟩
  · intro row hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨i.isLt, List.length_finRange.trans hi.symm⟩
  · intro row hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact Or.inl ⟨j.isLt, (congrArg Signature.arity hj).symm⟩
  · intro e
    rcases h with rfl | rfl
    · exact incidence (Or.inl rfl) e
    · exact incidence (Or.inr rfl) e

/-- Repeat each selecting value on the two spokes of its equality vertex. -/
def repeated {q pairs : ℕ} (a : Fin pairs → Fin q) : Fin (pairs * 2) → Fin q :=
  fun slot => a (finProdFinEquiv.symm slot).1

private def Agrees {q pairs : ℕ} (a : Fin (pairs * 2) → Fin q) : Prop :=
  ∀ k : Fin pairs, a (finProdFinEquiv (k, (1 : Fin 2))) = a (finProdFinEquiv (k, (0 : Fin 2)))

private instance {q pairs : ℕ} (a : Fin (pairs * 2) → Fin q) : Decidable (Agrees (pairs := pairs) a) := by
  unfold Agrees
  infer_instance

private theorem repeated_decode {q pairs : ℕ} {a : Fin (pairs * 2) → Fin q} (h : Agrees (pairs := pairs) a) :
    repeated (fun k => a (finProdFinEquiv (k, (0 : Fin 2)))) = a := by
  funext s
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective s
  have he (u : Fin 2) : repeated (fun k => a (finProdFinEquiv (k, (0 : Fin 2))))
      (finProdFinEquiv (k, u)) = a (finProdFinEquiv (k, u)) := by
    fin_cases u
    · change repeated (fun k => a (finProdFinEquiv (k, (0 : Fin 2)))) (finProdFinEquiv (k, 0)) = _
      simp only [repeated, Equiv.symm_apply_apply]
      rfl
    · change repeated (fun k => a (finProdFinEquiv (k, (0 : Fin 2)))) (finProdFinEquiv (k, 1)) = _
      rw [repeated, Equiv.symm_apply_apply]
      exact (h k).symm
  exact he t

private def selectingEquiv {q pairs : ℕ} : (Fin pairs → Fin q) ≃
    {a : Fin (pairs * 2) → Fin q // Agrees (pairs := pairs) a} where
  toFun a := ⟨repeated a, by intro k; simp only [repeated, Equiv.symm_apply_apply]⟩
  invFun a k := a.val (finProdFinEquiv (k, (0 : Fin 2)))
  left_inv a := by funext k; simp only [repeated, Equiv.symm_apply_apply]
  right_inv a := Subtype.ext (repeated_decode a.property)

private def split {q pairs : ℕ} : ((Fin 4 → Fin q) × (Fin (pairs * 2) → Fin q)) ≃
    (Fin (4 + pairs * 2) → Fin q) where
  toFun a := Fin.append a.1 a.2
  invFun a := (a ∘ Fin.castAdd _, a ∘ Fin.natAdd 4)
  left_inv a := by apply Prod.ext <;> funext k <;> simp
  right_inv a := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact (Fin.append_left _ _ i).trans rfl
    · exact (Fin.append_right _ _ j).trans rfl

theorem equality_table {K : Type} [Zero K] [One K] {q : ℕ} (a : Fin 2 → Fin q) :
    (equality K q 2).table a = if a 0 = a 1 then 1 else 0 := by
  have h : (∀ i j : Fin 2, a i = a j) ↔ a 0 = a 1 := by
    refine ⟨fun h => h 0 1, ?_⟩
    intro he i j
    fin_cases i <;> fin_cases j <;> simp [he]
  change (if ∀ i j : Fin 2, a i = a j then 1 else 0) = _
  by_cases he : a 0 = a 1
  · exact (ite_eq_left (h.mpr he)).trans (ite_eq_left he).symm
  · exact (ite_eq_right (he ∘ h.mp)).trans (ite_eq_right he).symm

private theorem completion_weight {K : Type} [CommSemiring K] {q pairs : ℕ}
    (p : Palette K q) (i : Fin p.left.length) (j : Fin p.right.length)
    (table : (Fin (4 + pairs * 2) → Fin q) → K) (hi : p.left.get i = ⟨_, table⟩)
    (hj : p.right.get j = equality K q 2) (a : Fin 4 → Fin q) (b : Fin (pairs * 2) → Fin q) :
    (code pairs i.val j.val).weight p (Fin.append a b) =
      if Agrees (pairs := pairs) b then table (Fin.append a b) else 0 := by
  classical
  let c := code pairs i.val j.val
  let state := Fin.append a b
  let left : Row (4 + pairs * 2) := ⟨i.val, List.finRange _⟩
  let right (k : Fin pairs) : Row (4 + pairs * 2) := ⟨j.val, selectingPorts k⟩
  have hl : rowValue p.left state left = table state := by
    refine (Code.rowValue_of_signature c p.left left state i rfl hi List.length_finRange).trans ?_
    apply congrArg table
    funext t
    apply congrArg state
    exact List.getElem_finRange (by simpa only [List.length_finRange] using t.isLt)
  let eqIndicator (k : Fin pairs) : K := if b (finProdFinEquiv (k, (1 : Fin 2))) =
    b (finProdFinEquiv (k, (0 : Fin 2))) then 1 else 0
  have hr (k : Fin pairs) : structuralValue p state (right k) = eqIndicator k := by
    have hstrip : structuralValue p state (right k) = rowValue p.right state (right k) :=
      ite_eq_right (fun h => (Nat.ne_of_lt j.isLt) h.2)
    let seen (t : Fin 2) := b (finProdFinEquiv (k, t.rev))
    have hseen (t : Fin 2) : state ((selectingPorts k).get (t.cast (by rfl))) = seen t := by
      fin_cases t
      · exact Fin.append_right a b (finProdFinEquiv (k, (1 : Fin 2)))
      · exact Fin.append_right a b (finProdFinEquiv (k, (0 : Fin 2)))
    have hp := Code.rowValue_of_signature c p.right (right k) state j rfl hj rfl
    exact hstrip.trans (hp.trans ((congrArg (equality K q 2).table (funext hseen)).trans (equality_table seen)))
  have hprod : ((c.right.map (structuralValue p state))).prod = if Agrees (pairs := pairs) b then 1 else 0 := by
    calc
      _ = ((List.finRange pairs).map eqIndicator).prod := by
        change (((List.finRange pairs).map right).map (structuralValue p state)).prod = _
        simp only [List.map_map, Function.comp_def, hr]
      _ = ∏ k : Fin (List.finRange pairs).length, eqIndicator (k.cast List.length_finRange) := by
        have he := (Fin.prod_univ_fun_getElem (List.finRange pairs) eqIndicator).symm
        simpa only [List.getElem_finRange] using he
      _ = ∏ k, eqIndicator k := Equiv.prod_comp (finCongr List.length_finRange) eqIndicator
      _ = _ := by
        by_cases h : Agrees (pairs := pairs) b
        · rw [ite_eq_left h]
          exact Finset.prod_eq_one (fun k _ => ite_eq_left (h k))
        · rw [ite_eq_right h]
          obtain ⟨k, hk⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  change (([left].map (rowValue p.left state)).prod * (c.right.map (structuralValue p state)).prod) = _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hl, hprod, mul_ite, mul_zero]
  rfl

/-- The open tensor is obtained by summing the selector over its repeated selecting values. -/
theorem value {K : Type} [CommSemiring K] {q pairs : ℕ}
    (p : Palette K q) (i : Fin p.left.length) (j : Fin p.right.length)
    (table : (Fin (4 + pairs * 2) → Fin q) → K) (hi : p.left.get i = ⟨_, table⟩)
    (hj : p.right.get j = equality K q 2) (a : Fin 4 → Fin q) :
    gadgetValue p (code pairs i.val j.val) a = ∑ b : Fin pairs → Fin q, table (Fin.append a (repeated b)) := by
  let c := code pairs i.val j.val
  let term (zi : Fin c.edgeCount → Fin q) := if ∀ t : Fin 4, zi (c.legs.get t).1 = a t then
    c.weight p zi else 0
  have hp (t : Fin 4) : (c.legs.get t).1 = Fin.castAdd (pairs * 2) t := by fin_cases t <;> rfl
  have hpin (x : Fin 4 → Fin q) (y : Fin (pairs * 2) → Fin q) :
      (∀ t : Fin c.legs.length, (split (x, y)) (c.legs.get t).1 = a t) ↔ x = a := by
    have hr (t : Fin 4) : split (x, y) (c.legs.get t).1 = x t :=
      (congrArg (split (x, y)) (hp t)).trans (Fin.append_left x y t)
    exact ⟨fun h => funext fun t => (hr t).symm.trans (h t),
      fun h t => (hr t).trans (congrFun h t)⟩
  let payload (b : Fin (pairs * 2) → Fin q) := if Agrees (pairs := pairs) b then table (Fin.append a b) else 0
  change (∑ b, term b) = _
  calc
    _ = ∑ a : (Fin 4 → Fin q) × (Fin (pairs * 2) → Fin q), term (split a) :=
      (Equiv.sum_comp split term).symm
    _ = ∑ x : Fin 4 → Fin q, ∑ y : Fin (pairs * 2) → Fin q,
        if x = a then c.weight p (Fin.append x y) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : x = a
      · exact (ite_eq_left ((hpin x y).mpr hx)).trans (ite_eq_left hx).symm
      · exact (ite_eq_right (hx ∘ (hpin x y).mp)).trans (ite_eq_right hx).symm
    _ = ∑ b, payload b := by
      rw [Finset.sum_eq_single a]
      · apply Finset.sum_congr rfl
        intro b _
        exact (ite_eq_left rfl).trans (completion_weight p i j table hi hj a b)
      · intro x _ hx
        simp [hx]
      · simp
    _ = ∑ b : {b : Fin (pairs * 2) → Fin q // Agrees (pairs := pairs) b}, table (Fin.append a b.val) := by
      simp only [payload, ← Finset.sum_filter]
      apply Finset.sum_subtype
      intro b
      simp
    _ = _ := (Equiv.sum_comp (selectingEquiv (q := q) (pairs := pairs))
      (fun b => table (Fin.append a b.val))).symm

end Undec.Network.EqualitySelectorClosure
