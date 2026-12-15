module

public import Undec.Medial.RestrictedCables
public import Undec.Network.Pictures
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression

/-! Ordered parallel duplication of a planar code. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

open Undec.Core.Holant.Source
open Permutation
open Undec.Network (VertexRows)

section Double

variable {α : Type}

private def doubleRotation (r : Equiv.Perm α) : Equiv.Perm (α ⊕ α) :=
  (BipartiteDegreeTwo.system (Equiv.refl α) r 1).left *
    (BipartiteDegreeTwo.system (Equiv.refl α) r 1).right

@[simp] private theorem doubleRotation_inl (r : Equiv.Perm α) (d : α) :
    doubleRotation r (.inl d) = .inr d := rfl

@[simp] private theorem doubleRotation_inr (r : Equiv.Perm α) (d : α) :
    doubleRotation r (.inr d) = .inl (r d) := rfl

private def doubleSystem (S : PermutationSystem α) : PermutationSystem (α ⊕ α) where
  left := doubleRotation S.left
  right := BipartiteDegreeTwo.crossPairing S.right

private theorem double_face (S : PermutationSystem α) (hp : Function.Involutive S.right) :
    (doubleSystem S).left * (doubleSystem S).right = Equiv.Perm.sumCongr (S.left * S.right) S.right := by
  have hinv (x : α) : S.right.symm x = S.right x := S.right.symm_apply_eq.mpr (hp x).symm
  ext x
  rcases x with d | d
  · rfl
  · change Sum.inr (S.right.symm d) = Sum.inr (S.right d)
    exact congrArg Sum.inr (hinv d)

private theorem double_vertexCount [Fintype α] [DecidableEq α] (S : PermutationSystem α) :
    Permutation.orbitCount (doubleSystem S).left = Permutation.orbitCount S.left := by
  unfold doubleSystem doubleRotation
  rw [BipartiteDegreeTwo.faceOrbitCount_eq]
  congr 1

private def project : α ⊕ α → α := Sum.elim id id

private theorem project_step (S : PermutationSystem α)
    (x y : α ⊕ α) (h : (doubleSystem S).Step x y) : S.Connected (project x) (project y) := by
  rcases h with h | h
  · change (doubleSystem S).left x = y at h
    subst y
    rcases x with d | d
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · change (doubleSystem S).right x = y at h
    subst y
    rcases x with d | d
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · have he : S.right (S.right.symm d) = d := S.right.apply_symm_apply d
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr he))

private theorem double_connected_layers (S : PermutationSystem α) (d : α) :
    (doubleSystem S).Connected (.inl d) (.inr d) := Relation.EqvGen.rel _ _ (Or.inl rfl)

private theorem embed_step (S : PermutationSystem α) (x y : α) (h : S.Step x y) :
    (doubleSystem S).Connected (.inl x) (.inl y) := by
  rcases h with h | h
  · change S.left x = y at h
    subst y
    exact (double_connected_layers S x).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  · change S.right x = y at h
    subst y
    have hpair : (doubleSystem S).Connected (.inl x) (.inr (S.right x)) :=
      Relation.EqvGen.rel _ _ (Or.inr rfl)
    exact hpair.trans _ _ _ (Relation.EqvGen.symm _ _ (double_connected_layers S (S.right x)))

private noncomputable def double_componentEquiv (S : PermutationSystem α) :
    (doubleSystem S).ComponentQuotient ≃ S.ComponentQuotient where
  toFun := Quotient.lift (fun x => ⟦project x⟧) fun _ _ h =>
    Quotient.sound (Permutation.eqvGen_map_of_rel project (project_step S) h)
  invFun := Quotient.lift (fun d => ⟦Sum.inl d⟧) fun _ _ h =>
    Quotient.sound (Permutation.eqvGen_map_of_rel Sum.inl (embed_step S) h)
  left_inv x := by
    refine Quotient.inductionOn x ?_
    rintro (d | d)
    · rfl
    · exact Quotient.sound (double_connected_layers S d)
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

private theorem double_euler [Fintype α] [DecidableEq α] (S : PermutationSystem α)
    (hp : Function.Involutive S.right) :
    (doubleSystem S).eulerPotential = S.eulerPotential - (Permutation.orbitCount S.right : ℤ) := by
  have hc : (doubleSystem S).componentCount = S.componentCount := Nat.card_congr (double_componentEquiv S)
  unfold PermutationSystem.eulerPotential
  rw [hc, double_vertexCount, double_face S hp, orbitCount_sumCongr]
  push_cast
  ring

private def doubleRow (l : List α) : List (α ⊕ α) := l.flatMap fun d => [.inl d, .inr d]

private theorem doubleRow_nodup (l : List α) (h : l.Nodup) : (doubleRow l).Nodup := by
  rw [doubleRow, List.nodup_flatMap]
  refine ⟨fun d _ => by simp, h.imp ?_⟩
  intro a b hab
  simp [List.disjoint_left, hab]

private theorem doubleRow_mem_left (l : List α) (d : α) :
    Sum.inl d ∈ doubleRow l ↔ d ∈ l := by simp [doubleRow]

private theorem doubleRow_mem_right (l : List α) (d : α) :
    Sum.inr d ∈ doubleRow l ↔ d ∈ l := by simp [doubleRow]

private theorem doubleRow_steps [DecidableEq α] {l : List α} (hn : l.Nodup) (d : α) (hd : d ∈ l) :
    (doubleRow l).formPerm (.inl d) = .inr d ∧
      (doubleRow l).formPerm (.inr d) = .inl (l.formPerm d) := by
  obtain ⟨pre, tail, rfl⟩ := List.append_of_mem hd
  have hrotate : pre ++ d :: tail ~r d :: (tail ++ pre) := List.isRotated_append
  have hrot₂ : doubleRow (pre ++ d :: tail) ~r doubleRow (d :: (tail ++ pre)) := by
    unfold doubleRow
    simp only [List.flatMap_append, ← List.cons_append]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn hrotate,
    List.formPerm_eq_of_isRotated (doubleRow_nodup _ hn) hrot₂]
  have hrest := hrotate.perm.nodup_iff.mp hn
  have hdouble := doubleRow_nodup _ hrest
  constructor
  · exact List.formPerm_apply_head _ _ _ hdouble
  · cases hex : tail ++ pre with
    | nil => simp [doubleRow]
    | cons next rest =>
      rw [hex] at hdouble hrest
      have hne : 1 + 1 < (doubleRow (d :: next :: rest)).length := by simp [doubleRow]
      have hstep := List.formPerm_apply_lt_getElem (doubleRow (d :: next :: rest)) hdouble 1 hne
      exact hstep.trans (congrArg Sum.inl (List.formPerm_apply_head _ _ _ hrest).symm)

private theorem doubleRows [DecidableEq α] {S : PermutationSystem α} {rows : List (List α)}
    (hr : VertexRows S.left rows) : VertexRows (doubleSystem S).left (rows.map doubleRow) := by
  have hflat : (rows.map doubleRow).flatten = doubleRow rows.flatten := by
    clear hr
    induction rows with
    | nil => rfl
    | cons row rest ih => simp only [List.map_cons, List.flatten_cons, ih, doubleRow, List.flatMap_append]
  refine ⟨hflat ▸ doubleRow_nodup _ hr.nodup, ?_, ?_⟩
  · rw [hflat]
    rintro (d | d)
    · exact (doubleRow_mem_left _ _).mpr (hr.covers d)
    · exact (doubleRow_mem_right _ _).mpr (hr.covers d)
  · intro row hi
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
    have hn := (List.nodup_flatten.mp hr.nodup).1 l hl
    rintro (d | d) hd
    · exact (doubleRow_steps hn d ((doubleRow_mem_left _ _).mp hd)).1
    · have hm := (doubleRow_mem_right _ _).mp hd
      exact (doubleRow_steps hn d hm).2.trans (congrArg Sum.inl (hr.follows l hl d hm))

end Double

section Code

variable (c : Undec.Code)

/-- Replace each edge occurrence by its two strands in cyclic order. -/
def cablePorts {n : ℕ} (side : Bool) (ports : List (Fin n)) : List (Fin (n * 2)) :=
  ports.flatMap fun edge => [port side edge 0, port side edge 1]

/-- Give each edge two parallel strands, with the opposite order on the structural side. -/
def cableCode : Undec.Code where
  edgeCount := c.edgeCount * 2
  left := c.left.map fun r => ⟨r.label, cablePorts false r.ports⟩
  right := c.right.map fun r => ⟨r.label, cablePorts true r.ports⟩
  legs := c.legs.flatMap fun d => [(port d.2 d.1 1, d.2), (port d.2 d.1 0, d.2)]

/-- Replace every listed tensor by its two-state cabled version. -/
def cablePalette {K : Type} [Zero K] (p : Undec.Palette K 2) : Undec.Palette K 2 :=
  ⟨p.left.map (physicalTensor false), p.right.map (physicalTensor true), false⟩

private def sumLayers (α : Type) : (α ⊕ α) ≃ α × Fin 2 where
  toFun
    | .inl x => (x, 0)
    | .inr x => (x, 1)
  invFun x := if x.2 = 0 then .inl x.1 else .inr x.1
  left_inv := by rintro (x | x) <;> rfl
  right_inv := by rintro ⟨x, i⟩; fin_cases i <;> rfl

private def reorderStrands (n : ℕ) : ((Fin n × Bool) × Fin 2) ≃ (Fin n × Fin 2) × Bool where
  toFun x := ((x.1.1, if x.1.2 then x.2.rev else x.2), x.1.2)
  invFun y := ((y.1.1, y.2), if y.2 then y.1.2.rev else y.1.2)
  left_inv := by rintro ⟨⟨i, b⟩, j⟩; cases b <;> simp
  right_inv := by rintro ⟨⟨i, j⟩, b⟩; cases b <;> simp

private def cableDartEquiv : (Undec.Dart c ⊕ Undec.Dart c) ≃ Undec.Dart (cableCode c) :=
  (sumLayers _).trans ((reorderStrands c.edgeCount).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))

private theorem cableDart_rows :
    ((c.legs.reverse :: c.vertexDartRows).map doubleRow).map (List.map (cableDartEquiv c)) =
      (cableCode c).legs.reverse :: (cableCode c).vertexDartRows := by
  simp only [List.map_cons]
  congr 1
  · simp only [doubleRow, cableCode, List.flatMap_reverse, Function.comp_def, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, List.map_reverse, List.map_flatMap,
      List.map_cons, List.map_nil]
    rfl
  · have ht (side : Bool) (r : Undec.Row c.edgeCount) :
        (doubleRow (r.ports.map (Undec.Code.tagDart side))).map (cableDartEquiv c) =
          (cablePorts side r.ports).map (Undec.Code.tagDart side) := by
      simp only [doubleRow, cablePorts, List.map_flatMap, List.map_cons, List.map_nil, List.flatMap_map]
      rfl
    simp only [Undec.Code.vertexDartRows, cableCode, List.map_append, List.map_map, Function.comp_def]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun r _ => ht false r)
      (List.map_congr_left fun r _ => ht true r)

private def logicalSystem {K : Type} {p : Undec.Palette K 2} (h : c.WellFormed p) :
    PermutationSystem (Undec.Dart c) := ⟨c.canonicalRotation h, Undec.flipPerm c⟩

private theorem cable_vertexRows {K : Type} {p : Undec.Palette K 2} (h : c.WellFormed p) :
    let e := cableDartEquiv c
    VertexRows (e ∘ (doubleSystem (logicalSystem c h)).left ∘ e.symm)
      ((cableCode c).legs.reverse :: (cableCode c).vertexDartRows) := by
  let e := cableDartEquiv c
  have hr := doubleRows (S := logicalSystem c h) (c.closedDartRows_vertexRows h)
  have hm := hr.map_equiv e (r' := e ∘ (doubleSystem (logicalSystem c h)).left ∘ e.symm)
    (fun d => by simp)
  exact cableDart_rows c ▸ hm

theorem cablePorts_length {n : ℕ} (side : Bool) (ports : List (Fin n)) :
    (cablePorts side ports).length = ports.length * 2 := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
    change (port side edge 0 :: port side edge 1 :: cablePorts side rest).length = (rest.length + 1) * 2
    simp only [List.length_cons, ih, Nat.add_mul, Nat.one_mul]

@[simp] theorem cableCode_left_length : (cableCode c).left.length = c.left.length := by
  simp [cableCode]

@[simp] theorem cableCode_right_length : (cableCode c).right.length = c.right.length := by
  simp [cableCode]

theorem cableCode_closed (h : c.legs = []) : (cableCode c).legs = [] := by
  simp [cableCode, h]

/-- The switched sides of the doubled legs agree with the original sides. -/
theorem cableCode_uniformBoundary (side : Bool)
    (uniform : ∀ i : Fin c.legs.length, (c.legs.get i).2 = side) :
    ∀ j : Fin (cableCode c).legs.length, ((cableCode c).legs.get j).2 = side := by
  intro j
  obtain ⟨dart, hd, hport⟩ := List.mem_flatMap.mp (List.get_mem _ j)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
  have hb : dart.2 = side := (congrArg Prod.snd hi).symm.trans (uniform i)
  rcases List.mem_pair.mp hport with e | e
  · exact (congrArg Prod.snd e).trans hb
  · exact (congrArg Prod.snd e).trans hb

private theorem cableRow_valid {K : Type} [Zero K] (side : Bool) {tensors : List (Undec.Signature K 2)}
    (r : Undec.Row c.edgeCount) (h : r.Valid tensors) :
    (⟨r.label, cablePorts side r.ports⟩ : Undec.Row (cableCode c).edgeCount).Valid
      (tensors.map (physicalTensor side)) := by
  obtain ⟨hi, ha⟩ := h
  let i : Fin tensors.length := ⟨r.label, hi⟩
  let j : Fin (tensors.map (physicalTensor side)).length := i.cast (List.length_map _).symm
  refine ⟨j.isLt, ?_⟩
  change (cablePorts side r.ports).length = ((tensors.map (physicalTensor side)).get j).arity
  have hj : (tensors.map (physicalTensor side)).get j = physicalTensor side (tensors.get i) :=
    List.getElem_map (physicalTensor side)
  exact (cablePorts_length side _).trans ((congrArg (· * 2) ha).trans (congrArg Undec.Signature.arity hj).symm)

/-- In a code with all exposed ends on one side, parallel duplication is well formed over the cabled palette. -/
theorem cableCode_wellFormed {K : Type} [Zero K] {p : Undec.Palette K 2}
    (h : c.WellFormed p) (finite : p.equalities = false) (side : Bool)
    (uniform : ∀ i : Fin c.legs.length, (c.legs.get i).2 = side) :
    (cableCode c).WellFormed (cablePalette p) := by
  apply (cableCode c).wellFormed_of_vertexRows (cable_vertexRows c h) side (cableCode_uniformBoundary c side uniform)
  · intro r hr
    change r ∈ c.left.map (fun source => ⟨source.label, cablePorts false source.ports⟩) at hr
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
    exact cableRow_valid c false source (h.1 source hs)
  · intro r hr
    change r ∈ c.right.map (fun source => ⟨source.label, cablePorts true source.ports⟩) at hr
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
    have hv : source.Valid p.right := (h.2.1 source hs).resolve_right (by simp [finite])
    exact Or.inl (cableRow_valid c true source hv)

private def logicalMapIso {K : Type} {p : Undec.Palette K 2} (h : c.WellFormed p) :
    (logicalSystem c h).Isomorphism ((c.toMapCode h).componentPermutationSystem (c.toMapCode_wellFormed h)) where
  pointEquiv := c.dartNumber
  left_commutes d := (c.toMapCode_rotation h d).symm
  right_commutes d := (c.toMapCode_pairing h d).symm

private theorem pairing_orbitCount : Permutation.orbitCount (Undec.flipPerm c) = c.edgeCount := by
  let e : (Fin c.edgeCount ⊕ Fin c.edgeCount) ≃ Undec.Dart c :=
    (sumLayers _).trans (Equiv.prodCongr (Equiv.refl _) (finTwoEquiv.trans Equiv.boolNot))
  let p := BipartiteDegreeTwo.crossPairing (Equiv.refl (Fin c.edgeCount))
  have he : Permutation.orbitCount p = Permutation.orbitCount (Undec.flipPerm c) :=
    orbitCount_conj_equiv e (by rintro (d | d) <;> rfl)
  have hp := BipartiteDegreeTwo.faceOrbitCount_eq (Equiv.refl (Fin c.edgeCount))
    (1 : Equiv.Perm (Fin c.edgeCount)) (1 : Equiv.Perm (Fin c.edgeCount))
  rw [← he]
  simpa [p, BipartiteDegreeTwo.system, BipartiteDegreeTwo.compressedSystem,
    BipartiteDegreeTwo.compressedPairing, Permutation.orbitCount_one] using hp

/-- Parallel duplication preserves the plane rotation and contributes one new face per old edge. -/
theorem cableCode_isPlane {K L : Type} {p : Undec.Palette K 2} {p' : Undec.Palette L 2}
    (h : c.WellFormed p) (hp : c.IsPlane) (hc : (cableCode c).WellFormed p') :
    (cableCode c).IsPlane := by
  let t := cableCode c
  let old := logicalSystem c h
  let double := doubleSystem old
  let new := logicalSystem t hc
  let iso : double.Isomorphism new := by
    refine ⟨cableDartEquiv c, ?_, ?_⟩
    · intro d
      have he := (cable_vertexRows c h).rotation_eq (t.closedDartRows_vertexRows hc)
      change cableDartEquiv c (double.left d) = t.canonicalRotation hc (cableDartEquiv c d)
      simpa [Function.comp_def] using congrFun he (cableDartEquiv c d)
    · rintro (⟨d, b⟩ | ⟨d, b⟩) <;> cases b <;> rfl
  apply (t.isPlane_iff_toMapCode hc).mpr
  apply ((t.toMapCode hc).isPlanar_iff_componentEulerMeasure_eq_zero (t.toMapCode_wellFormed hc)).mpr
  rw [(t.toMapCode hc).componentEulerMeasure_eq_eulerPotential_add_edgeCount (t.toMapCode_wellFormed hc),
    ← (logicalMapIso t hc).eulerPotential_eq, ← iso.eulerPotential_eq, t.toMapCode_edgeCount hc]
  have hsrc := ((c.toMapCode h).isPlanar_iff_componentEulerMeasure_eq_zero (c.toMapCode_wellFormed h)).mp
    ((c.isPlane_iff_toMapCode h).mp hp)
  rw [(c.toMapCode h).componentEulerMeasure_eq_eulerPotential_add_edgeCount (c.toMapCode_wellFormed h),
    ← (logicalMapIso c h).eulerPotential_eq, c.toMapCode_edgeCount h] at hsrc
  have hinv : Function.Involutive old.right := by rintro ⟨d, b⟩; cases b <;> rfl
  rw [double_euler old hinv]
  change old.eulerPotential - (Permutation.orbitCount (Undec.flipPerm c) : ℤ) + (c.edgeCount * 2 : ℕ) = 0
  rw [pairing_orbitCount c]
  push_cast
  linarith

end Code

end Undec.Medial.RestrictedCables
