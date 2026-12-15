module

public import Undec.Medial.RestrictedCables
public import Undec.Network.SelectorRotation

/-! Closing the two selecting cables with one junction. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

open Undec.Core.Holant.Source
open scoped BigOperators

/-- The selecting pair is four adjacent physical spokes. The junction meets them in reverse cyclic order. -/
def selectorClosure (selectLabel junctionLabel : ℕ) : Undec.Code where
  edgeCount := 12
  left := [⟨selectLabel, List.finRange 12⟩]
  right := [⟨junctionLabel, (List.finRange 4).reverse.map (Fin.natAdd 8)⟩]
  legs := (List.finRange 8).map fun i => (Fin.castAdd 4 i, true)

@[simp] theorem selectorClosure_width (i j : ℕ) : (selectorClosure i j).legs.length = 8 := rfl

@[simp] theorem selectorClosure_side (i j : ℕ) (p : Fin (selectorClosure i j).legs.length) :
    ((selectorClosure i j).legs.get p).2 = true := by
  fin_cases p <;> rfl

private theorem selectorClosure_incidence (e : Fin 12) :
    (Undec.sidePorts (selectorClosure 0 0).left).count e + (selectorClosure 0 0).legs.count (e, false) = 1 ∧
    (Undec.sidePorts (selectorClosure 0 0).right).count e + (selectorClosure 0 0).legs.count (e, true) = 1 ∧
    (selectorClosure 0 0).legs.count (e, false) + (selectorClosure 0 0).legs.count (e, true) ≤ 1 := by
  fin_cases e <;> decide

private def closureRotationRight : Equiv.Perm (Fin 12) :=
  ((finSumFinEquiv : Fin 8 ⊕ Fin 4 ≃ Fin 12).symm.trans
    (Equiv.Perm.sumCongr (finRotate 8).symm (finRotate 4).symm)).trans finSumFinEquiv

private def closureRotation : Equiv.Perm (Fin 12 × Bool) where
  toFun a := (if a.2 then closureRotationRight a.1 else finRotate 12 a.1, a.2)
  invFun a := (if a.2 then closureRotationRight.symm a.1 else (finRotate 12).symm a.1, a.2)
  left_inv := by rintro ⟨d, b⟩; cases b <;> simp
  right_inv := by rintro ⟨d, b⟩; cases b <;> simp

private theorem closureRotation_matches (i j : ℕ) : Undec.RotationMatches (selectorClosure i j) closureRotation := by
  have hl : ∀ t : Fin (List.finRange 12).length,
      closureRotation ((List.finRange 12).get t, false) = (Undec.cyclicNext (List.finRange 12) t, false) := by
    intro t
    fin_cases t <;> decide
  let ports := (List.finRange 4).reverse.map (Fin.natAdd 8)
  have hright : ∀ t : Fin ports.length,
      closureRotation (ports.get t, true) = (Undec.cyclicNext ports t, true) := by
    intro t
    fin_cases t <;> decide
  have hb : ∀ t : Fin (selectorClosure 0 0).legs.length,
      closureRotation (Undec.cyclicNext (selectorClosure 0 0).legs t) = (selectorClosure 0 0).legs.get t := by
    intro t
    fin_cases t <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro row hr
    have he : row = ⟨i, List.finRange 12⟩ := List.mem_singleton.mp hr
    subst row
    exact hl
  · intro row hr
    have he : row = ⟨j, (List.finRange 4).reverse.map (Fin.natAdd 8)⟩ := List.mem_singleton.mp hr
    subst row
    exact hright
  · exact hb

private theorem closureMap_isPlanar :
    (Undec.Core.Holant.Bridge.toMapCode (selectorClosure 0 0).toHolant closureRotation).IsPlanar := by
  let c := selectorClosure 0 0
  let base := Undec.Network.fullBundleMap c
  let first := c.dartNumber ((0 : Fin 12), true)
  let second := c.dartNumber ((8 : Fin 12), true)
  have hbase := Undec.Network.fullBundleMap_planar c
  have hsame := Undec.Network.fullBundleMap_sameRight c (0 : Fin 12) (8 : Fin 12)
  have hcut := base.joinVertexCorners_isPlanar_of_sameVertex hbase first second hsame
  have hrot : ∀ d : Fin 24,
      ((Undec.Network.fullBundleMap (selectorClosure 0 0)).joinVertexCorners (1 : Fin 24) (17 : Fin 24)).rotation d =
        (Undec.Core.Holant.Bridge.toMapCode (selectorClosure 0 0).toHolant closureRotation).rotation d := by
    intro d
    fin_cases d <;> apply Fin.ext <;> decide
  have he : base.joinVertexCorners first second =
      Undec.Core.Holant.Bridge.toMapCode c.toHolant closureRotation := by
    exact Undec.Network.mapCode_eq_of_tables (funext hrot) rfl
  exact he ▸ hcut

variable {K : Type} [Semiring K]

/-- The fixed selector-closing code is well formed whenever the actual tensors occupy its two labels. -/
theorem selectorClosure_wellFormed (p : Undec.Palette K 2) (i : Fin p.left.length) (j : Fin p.right.length)
    (hi : p.left.get i = selector K) (hj : p.right.get j = junction K) :
    (selectorClosure i.val j.val).WellFormed p := by
  refine ⟨?_, ?_, fun edge => selectorClosure_incidence edge⟩
  · intro row hr
    have he : row = ⟨i.val, List.finRange 12⟩ := List.mem_singleton.mp hr
    subst row
    exact ⟨i.isLt, (congrArg Undec.Signature.arity hi).symm⟩
  · intro row hr
    have he : row = ⟨j.val, (List.finRange 4).reverse.map (Fin.natAdd 8)⟩ := List.mem_singleton.mp hr
    subst row
    exact Or.inl ⟨j.isLt, (congrArg Undec.Signature.arity hj).symm⟩

omit [Semiring K] in
/-- The selector and junction fit inside one plane disk with the data ports in their original order. -/
theorem selectorClosure_isPlane {p : Undec.Palette K 2} {i j : ℕ}
    (hw : (selectorClosure i j).WellFormed p) : (selectorClosure i j).IsPlane := by
  let c := selectorClosure i j
  have hrotation : c.canonicalRotation hw = closureRotation :=
    (c.rotationMatches_unique hw closureRotation (closureRotation_matches i j)).symm
  apply (c.isPlane_iff_toMapCode hw).mpr
  change (Undec.Core.Holant.Bridge.toMapCode c.toHolant (c.canonicalRotation hw)).IsPlanar
  rw [hrotation]
  exact closureMap_isPlanar

/-- Two consecutive cables carrying the same logical state. -/
def selectBits (tag : Fin 2) : Fin 4 → Fin 2 := ![tag, tag.rev, tag, tag.rev]

set_option maxRecDepth 8192 in
private theorem junction_reverse_table : ∀ b : Fin 4 → Fin 2,
    (junction ℕ).table (b ∘ Fin.revPerm) = if b = selectBits 0 ∨ b = selectBits 1 then 1 else 0 := by
  let _ : DecidablePred (fun b : Fin 4 → Fin 2 =>
    (junction ℕ).table (b ∘ Fin.revPerm) = if b = selectBits 0 ∨ b = selectBits 1 then 1 else 0) :=
    fun _ => Nat.decEq _ _
  exact of_decide_eq_true rfl

private theorem encode_selector (a : Fin 4 → Fin 2) (tag : Fin 2) :
    Fin.append (m := 8) (n := 4) (encode false a) (selectBits tag) =
      encode false (Fin.append a (fun _ : Fin 2 => tag)) := by
  funext i
  fin_cases i <;> rfl

private theorem cabled_prefix {a : Fin 8 → Fin 2} {b : Fin 4 → Fin 2}
    (h : IsCabled (n := 6) (Fin.append (m := 8) (n := 4) a b)) : IsCabled (n := 4) a := by
  have he (i : Fin 4) (j : Fin 2) :
      Fin.append (m := 8) (n := 4) a b (port false (Fin.castAdd 2 i) j) = a (port false i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  intro i
  exact (he i 1).symm.trans ((h (Fin.castAdd 2 i)).trans (congrArg Fin.rev (he i 0)))

/-- Substitution of the two accepted selecting pairs gives one term for each smoothing. -/
private theorem selectorClosure_nat_table (a : Fin 8 → Fin 2) :
    (∑ b : Fin 4 → Fin 2,
      (selector ℕ).table (Fin.append (m := 8) (n := 4) a b) * (junction ℕ).table (b ∘ Fin.revPerm)) =
      (payload ℕ).table a := by
  classical
  let f (b : Fin 4 → Fin 2) := (selector ℕ).table (Fin.append (m := 8) (n := 4) a b)
  have hneq : selectBits 0 ≠ selectBits 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)
  calc
    _ = ∑ b, ((if b = selectBits 0 then f b else 0) + (if b = selectBits 1 then f b else 0)) := by
      apply Finset.sum_congr rfl
      intro b _
      change f b * (junction ℕ).table (b ∘ Fin.revPerm) = _
      rw [junction_reverse_table]
      by_cases h₀ : b = selectBits 0 <;> by_cases h₁ : b = selectBits 1
      · exact (hneq (h₀.symm.trans h₁)).elim
      all_goals simp [h₀, h₁, hneq, hneq.symm]
    _ = f (selectBits 0) + f (selectBits 1) := by simp [Finset.sum_add_distrib]
    _ = _ := by
      by_cases ha : IsCabled (n := 4) a
      · let v := decode (n := 4) false a
        have he : a = encode false v := (encode_decode ha false).symm
        change (selector ℕ).table (Fin.append (m := 8) (n := 4) a (selectBits 0)) +
          (selector ℕ).table (Fin.append (m := 8) (n := 4) a (selectBits 1)) = _
        have hx : ∀ a' : Fin 8 → Fin 2, a' = encode false v →
            (selector ℕ).table (Fin.append (m := 8) (n := 4) a' (selectBits 0)) +
              (selector ℕ).table (Fin.append (m := 8) (n := 4) a' (selectBits 1)) = (payload ℕ).table a' := by
          intro a' ha'
          subst a'
          rw [encode_selector, encode_selector]
          have hsum := selector_capping_sum (K := ℕ) v
          rw [Fin.sum_univ_two] at hsum
          exact hsum
        exact hx a he
      · have hzero (tag : Fin 2) : f (selectBits tag) = 0 := by
          change (if IsCabled (n := 6) (Fin.append (m := 8) (n := 4) a (selectBits tag)) then
            (logicalSelector ℕ).table (decode (n := 6) false (Fin.append (m := 8) (n := 4) a (selectBits tag))) else 0) = 0
          exact ite_eq_right (ha ∘ cabled_prefix)
        rw [hzero, hzero, zero_add]
        exact (ite_eq_right ha).symm

private theorem selector_natural (a : Fin 12 → Fin 2) : (selector K).table a = ↑((selector ℕ).table a) := by
  unfold selector physicalTensor logicalSelector
  dsimp only
  split_ifs <;> simp

private theorem junction_natural (a : Fin 4 → Fin 2) : (junction K).table a = ↑((junction ℕ).table a) := by
  unfold junction physicalTensor Undec.equality
  dsimp only
  split_ifs <;> simp

theorem payload_natural (a : Fin 8 → Fin 2) : (payload K).table a = ↑((payload ℕ).table a) := by
  unfold payload physicalTensor logicalPayload Undec.Medial.loopTensor
  dsimp only
  split_ifs <;> simp [one_add_one_eq_two]

/-- A junction closes two adjacent cables by summing their two common states. -/
theorem junctionContract (F : (Fin 4 → Fin 2) → K) :
    (∑ y : Fin 4 → Fin 2, F y * (junction K).table (y ∘ Fin.revPerm)) =
      F (selectBits 0) + F (selectBits 1) := by
  classical
  have hneq : selectBits 0 ≠ selectBits 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)
  calc
    _ = ∑ y, ((if y = selectBits 0 then F y else 0) + (if y = selectBits 1 then F y else 0)) := by
      apply Finset.sum_congr rfl
      intro y _
      have hj : (junction K).table (y ∘ (Fin.revPerm : Fin 4 ≃ Fin 4)) =
          if y = selectBits 0 ∨ y = selectBits 1 then 1 else 0 := by
        refine (junction_natural (K := K) _).trans ((congrArg Nat.cast (junction_reverse_table y)).trans ?_)
        split_ifs <;> simp
      refine (congrArg (F y * ·) hj).trans ?_
      by_cases h₀ : y = selectBits 0 <;> by_cases h₁ : y = selectBits 1
      · exact (hneq (h₀.symm.trans h₁)).elim
      all_goals simp [h₀, h₁, hneq, hneq.symm]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The physical junction contraction returns the two-smoothing payload exactly. -/
theorem selectorClosure_table (a : Fin 8 → Fin 2) :
    (∑ b : Fin 4 → Fin 2,
      (selector K).table (Fin.append (m := 8) (n := 4) a b) * (junction K).table (b ∘ Fin.revPerm)) =
      (payload K).table a := by
  let term (b : Fin 4 → Fin 2) :=
    (selector ℕ).table (Fin.append (m := 8) (n := 4) a b) * (junction ℕ).table (b ∘ Fin.revPerm)
  calc
    _ = ∑ b : Fin 4 → Fin 2, (term b : K) := by
      apply Finset.sum_congr rfl
      intro b _
      exact (congrArg₂ (· * ·) (selector_natural _) (junction_natural _)).trans (Nat.cast_mul _ _).symm
    _ = ((∑ b, term b : ℕ) : K) := (Nat.cast_sum _ _).symm
    _ = _ := (congrArg Nat.cast (selectorClosure_nat_table a)).trans (payload_natural a).symm

private def splitAssignment : ((Fin 8 → Fin 2) × (Fin 4 → Fin 2)) ≃ (Fin 12 → Fin 2) where
  toFun pair := Fin.append pair.1 pair.2
  invFun state := (state ∘ Fin.castAdd 4, state ∘ Fin.natAdd 8)
  left_inv pair := by
    apply Prod.ext <;> funext i <;> simp
  right_inv state := by
    funext i
    fin_cases i <;> rfl

private theorem closure_weight {L : Type} [CommSemiring L] (p : Undec.Palette L 2)
    (i : Fin p.left.length) (j : Fin p.right.length) (hi : p.left.get i = selector L)
    (hj : p.right.get j = junction L) (a : Fin 12 → Fin 2) :
    (selectorClosure i.val j.val).weight p a =
      (selector L).table a * (junction L).table (fun k : Fin 4 => a (Fin.natAdd 8 k.rev)) := by
  let c := selectorClosure i.val j.val
  let l : Undec.Row 12 := ⟨i.val, List.finRange 12⟩
  let r : Undec.Row 12 := ⟨j.val, (List.finRange 4).reverse.map (Fin.natAdd 8)⟩
  have hl : Undec.rowValue p.left a l = (selector L).table a := by
    refine (Undec.Code.rowValue_of_signature c p.left l a i rfl hi rfl).trans ?_
    apply congrArg (selector L).table
    funext t
    change a ((List.finRange 12).get _) = a t
    apply congrArg a
    exact List.getElem_finRange t.isLt
  have hr : Undec.rowValue p.right a r = (junction L).table (fun k : Fin 4 => a (Fin.natAdd 8 k.rev)) := by
    refine (Undec.Code.rowValue_of_signature c p.right r a j rfl hj rfl).trans ?_
    apply congrArg (junction L).table
    have hp : ∀ t : Fin 4,
        ((List.finRange 4).reverse.map (Fin.natAdd 8)).get (t.cast (by rfl)) = Fin.natAdd 8 t.rev := by
      intro t
      fin_cases t <;> rfl
    funext t
    exact congrArg a (hp t)
  have hw : Undec.structuralValue p a r = Undec.rowValue p.right a r := by
    unfold Undec.structuralValue
    exact ite_eq_right (fun h => (Nat.ne_of_lt j.isLt) h.2)
  change (([l].map (Undec.rowValue p.left a)).prod) * (([r].map (Undec.structuralValue p a)).prod) = _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hl, hw, hr]

set_option maxHeartbeats 900000 in
/-- At the eight exposed data spokes, the plane completion has precisely the physical loop tensor. -/
theorem selectorClosure_value {L : Type} [CommSemiring L] (p : Undec.Palette L 2)
    (i : Fin p.left.length) (j : Fin p.right.length) (hi : p.left.get i = selector L)
    (hj : p.right.get j = junction L) (a : Fin 8 → Fin 2) :
    Undec.gadgetValue p (selectorClosure i.val j.val) a = (payload L).table a := by
  let c := selectorClosure i.val j.val
  let guarded (b : Fin 12 → Fin 2) := if ∀ t : Fin 8, b (c.legs.get t).1 = a t then
    c.weight p b else 0
  have hport (t : Fin 8) : (c.legs.get t).1 = Fin.castAdd 4 t := by
    fin_cases t <;> rfl
  have hmatch (b : (Fin 8 → Fin 2) × (Fin 4 → Fin 2)) :
      (∀ t : Fin 8, splitAssignment b (c.legs.get t).1 = a t) ↔ b.1 = a := by
    have he (t : Fin 8) : splitAssignment b (c.legs.get t).1 = b.1 t := by
      rw [hport]
      exact Fin.append_left b.1 b.2 t
    exact ⟨fun hm => funext (fun t => (he t).symm.trans (hm t)),
      fun hm t => (he t).trans (congrFun hm t)⟩
  have hright (b : (Fin 8 → Fin 2) × (Fin 4 → Fin 2)) :
      (fun k : Fin 4 => splitAssignment b (Fin.natAdd 8 k.rev)) = b.2 ∘ Fin.revPerm := by
    funext k
    exact Fin.append_right b.1 b.2 k.rev
  calc
    _ = ∑ b : (Fin 8 → Fin 2) × (Fin 4 → Fin 2), guarded (splitAssignment b) :=
      (Equiv.sum_comp splitAssignment guarded).symm
    _ = ∑ x : Fin 8 → Fin 2, ∑ y : Fin 4 → Fin 2,
        if x = a then (selector L).table (Fin.append (m := 8) (n := 4) x y) *
          (junction L).table (y ∘ Fin.revPerm) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hw := closure_weight p i j hi hj (splitAssignment (x, y))
      have hg := hright (x, y)
      change c.weight p (splitAssignment (x, y)) = _ at hw
      have hm := hmatch (x, y)
      by_cases hx : x = a
      · rw [ite_eq_left hx]
        calc
          _ = c.weight p (splitAssignment (x, y)) := ite_eq_left (hm.mpr hx)
          _ = _ := hw.trans (congrArg ((selector L).table (splitAssignment (x, y)) * ·) (congrArg (junction L).table hg))
      · rw [ite_eq_right hx]
        exact ite_eq_right (hx ∘ hm.mp)
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · simpa only [ite_eq_left rfl, ite_true] using selectorClosure_table a
      · intro b _ hb
        simp [hb]
      · simp

end Undec.Medial.RestrictedCables
