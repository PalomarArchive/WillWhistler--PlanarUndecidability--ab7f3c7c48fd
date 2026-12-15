module

public import Undec.Network.PhysicalCaps
public import Undec.Network.Coefficients

/-! Insert a tiled switch at the hub of a subdivided cap. -/

@[expose] public section

namespace Undec

open scoped BigOperators
open Core.Holant.Source
open Network (VertexRows)

namespace Code

variable (c : Code)

def boundaryPorts : List (Fin c.edgeCount) := c.legs.reverse.map Prod.fst

def rowLift (extra : ℕ) (r : Row c.edgeCount) : Row (c.edgeCount + extra) :=
  r.mapEdges (Fin.castAdd extra)

def payloadPorts (extra : ℕ) : List (Fin (c.edgeCount + extra)) :=
  (List.finRange extra).map (Fin.natAdd c.edgeCount)

def hubRow (extra label : ℕ) : Row (c.edgeCount + extra) :=
  ⟨label, (c.boundaryPorts.map (Fin.castAdd extra)) ++ c.payloadPorts extra⟩

theorem hubRow_ports_length (extra label : ℕ) :
    (c.hubRow extra label).ports.length = c.legs.length + extra := by
  simp [hubRow, boundaryPorts, payloadPorts]

/-- Fill the boundary of a cap with a constraint vertex. Its further ports
leave through the marked corner, in their original tensor order. -/
def attachAtConstraintBoundary (extra label : ℕ) : Code where
  edgeCount := c.edgeCount + extra
  left := c.hubRow extra label :: c.left.map (c.rowLift extra)
  right := c.right.map (c.rowLift extra)
  legs := (c.payloadPorts extra).map fun e => (e, true)

theorem attachAtConstraintBoundary_legs_length (extra label : ℕ) :
    (c.attachAtConstraintBoundary extra label).legs.length = extra := by
  simp [attachAtConstraintBoundary, payloadPorts]

theorem attachAtConstraintBoundary_legs_get (extra label : ℕ)
    (i : Fin (c.attachAtConstraintBoundary extra label).legs.length) :
    (c.attachAtConstraintBoundary extra label).legs.get i =
      (Fin.natAdd c.edgeCount (i.cast (c.attachAtConstraintBoundary_legs_length extra label)), true) := by
  have hi : i.val < extra := (i.cast (c.attachAtConstraintBoundary_legs_length extra label)).isLt
  have hbound : i.val <
      (((List.finRange extra).map (Fin.natAdd c.edgeCount)).map fun e => (e, true)).length := by
    simpa only [List.length_map, List.length_finRange] using hi
  change (((List.finRange extra).map (Fin.natAdd c.edgeCount)).map fun e => (e, true))[i.val]'hbound = _
  rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
  rfl

/-- The new boundary legs all leave the added constraint at the hub. -/
theorem attachAtConstraintBoundary_legs_at_hub (extra label : ℕ)
    (i : Fin (c.attachAtConstraintBoundary extra label).legs.length) :
    ((c.attachAtConstraintBoundary extra label).legs.get i).1 ∈ (c.hubRow extra label).ports := by
  rw [c.attachAtConstraintBoundary_legs_get]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨i.cast (c.attachAtConstraintBoundary_legs_length extra label), List.mem_finRange _, rfl⟩)

private theorem sidePorts_rowLift (extra : ℕ) (rows : List (Row c.edgeCount)) :
    sidePorts (rows.map (c.rowLift extra)) = (sidePorts rows).map (Fin.castAdd extra) := by
  simp only [sidePorts, List.flatMap_map, List.map_flatMap, rowLift]

private theorem boundaryPorts_count
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false) (edge : Fin c.edgeCount) :
    c.boundaryPorts.count edge = c.legs.count (edge, false) := by
  have htags : (c.legs.map Prod.fst).map (fun e => (e, false)) = c.legs := by
    rw [List.map_map]
    calc
      _ = c.legs.map id := List.map_congr_left (fun dart hmem => by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
        exact Prod.ext rfl (hside i).symm)
      _ = _ := congrFun List.map_id_fun c.legs
  unfold boundaryPorts
  rw [List.map_reverse, List.count_reverse]
  exact ((List.count_map_of_injective (c.legs.map Prod.fst)
    (fun e => (e, false)) (fun _ _ h => congrArg Prod.fst h) edge).symm).trans
      (congrArg (List.count (edge, false)) htags)

private theorem no_true_boundary
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false) (edge : Fin c.edgeCount) :
    c.legs.count (edge, true) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact Bool.noConfusion ((congrArg Prod.snd hi).symm.trans (hside i))

private theorem count_payloadPorts_old (extra : ℕ) (edge : Fin c.edgeCount) :
    (c.payloadPorts extra).count (Fin.castAdd extra edge) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have hv := congrArg Fin.val hi
  change c.edgeCount + i.val = edge.val at hv
  have hlt := edge.isLt
  omega

private theorem count_liftedPorts_new (extra : ℕ) (ports : List (Fin c.edgeCount)) (i : Fin extra) :
    (ports.map (Fin.castAdd extra)).count (Fin.natAdd c.edgeCount i) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨e, _, he⟩ := List.mem_map.mp hm
  have hv := congrArg Fin.val he
  change e.val = c.edgeCount + i.val at hv
  have hlt := e.isLt
  omega

private theorem count_payloadPorts_new (extra : ℕ) (i : Fin extra) :
    (c.payloadPorts extra).count (Fin.natAdd c.edgeCount i) = 1 := by
  have hn := List.nodup_finRange extra
  have hi : i ∈ List.finRange extra := List.mem_finRange _
  rw [payloadPorts, List.count_map_of_injective _ _ (Fin.natAdd_injective _ _)]
  exact Nat.le_antisymm (List.nodup_iff_count_le_one.mp hn i) (List.count_pos_iff.mpr hi)

theorem attachAtConstraintBoundary_wellFormed {K : Type} {q : ℕ} {palette : Palette K q}
    (h : c.WellFormed palette) (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false)
    (extra label : ℕ) (hhub : (c.hubRow extra label).Valid palette.left) :
    (c.attachAtConstraintBoundary extra label).WellFormed palette := by
  refine ⟨?_, ?_, ?_⟩
  · intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hhub
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hl, ha⟩ := h.1 old hold
      exact ⟨hl, (List.length_map _).trans ha⟩
  · intro row hr
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hr
    rcases h.2.1 old hold with hh | he
    · obtain ⟨hl, ha⟩ := hh
      exact Or.inl ⟨hl, (List.length_map _).trans ha⟩
    · exact Or.inr ⟨he.1, he.2.1, fun hm => he.2.2 (List.map_eq_nil_iff.mp hm)⟩
  · intro edge
    change Fin (c.edgeCount + extra) at edge
    let t := c.attachAtConstraintBoundary extra label
    have hl : sidePorts t.left =
        (c.boundaryPorts.map (Fin.castAdd extra)) ++ c.payloadPorts extra ++
          (sidePorts c.left).map (Fin.castAdd extra) := by
      change (c.hubRow extra label).ports ++ sidePorts (c.left.map (c.rowLift extra)) = _
      rw [c.sidePorts_rowLift]
      rfl
    have hr : sidePorts t.right = (sidePorts c.right).map (Fin.castAdd extra) :=
      c.sidePorts_rowLift extra c.right
    have hf (k : Fin (c.edgeCount + extra)) : t.legs.count (k, false) = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hm
      obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      exact Bool.noConfusion (congrArg Prod.snd he)
    have ht (k : Fin (c.edgeCount + extra)) : t.legs.count (k, true) = (c.payloadPorts extra).count k :=
      List.count_map_of_injective _ (fun k => (k, true)) (fun _ _ he => congrArg Prod.fst he) k
    change (sidePorts t.left).count edge + t.legs.count (edge, false) = 1 ∧
      (sidePorts t.right).count edge + t.legs.count (edge, true) = 1 ∧
      t.legs.count (edge, false) + t.legs.count (edge, true) ≤ 1
    have hex (x : Fin c.edgeCount ⊕ Fin extra) : finSumFinEquiv x =
        x.elim (Fin.castAdd extra) (Fin.natAdd c.edgeCount) := by cases x <;> rfl
    obtain ⟨xs, rfl⟩ := finSumFinEquiv.surjective edge
    rw [hex]
    cases xs with
    | inl old =>
        simp only [Sum.elim_inl]
        rw [hl, hr, hf, ht, List.count_append, List.count_append,
          List.count_map_of_injective _ _ (Fin.castAdd_injective _ _),
          List.count_map_of_injective _ _ (Fin.castAdd_injective _ _),
          List.count_map_of_injective _ _ (Fin.castAdd_injective _ _),
          c.count_payloadPorts_old, c.boundaryPorts_count hside]
        have hcount := h.2.2 old
        rw [c.no_true_boundary hside] at hcount
        omega
    | inr new =>
        simp only [Sum.elim_inr]
        rw [hl, hr, hf, ht, List.count_append, List.count_append,
          c.count_liftedPorts_new, c.count_liftedPorts_new, c.count_liftedPorts_new,
          c.count_payloadPorts_new]
        decide

noncomputable def codeSystem {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    PermutationSystem (Dart c) :=
  ⟨c.canonicalRotation h, flipPerm c⟩

theorem codeSystem_euler {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (hp : c.IsPlane) :
    (c.codeSystem h).eulerPotential + c.edgeCount = 0 := by
  let map := c.toMapCode h
  let hm := c.toMapCode_wellFormed h
  let iso : (c.codeSystem h).Isomorphism (map.componentPermutationSystem hm) :=
    ⟨c.dartNumber, fun d => (c.toMapCode_rotation h d).symm,
      fun d => (c.toMapCode_pairing h d).symm⟩
  have hplane := (c.isPlane_iff_toMapCode h).mp hp
  have hz := (map.isPlanar_iff_componentEulerMeasure_eq_zero hm).mp hplane
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hm, ← iso.eulerPotential_eq] at hz
  rw [show map.edgeCount = c.edgeCount from c.toMapCode_edgeCount h] at hz
  exact hz

def bundleSystem (n : ℕ) : PermutationSystem (Fin n ⊕ Fin n) :=
  BipartiteDegreeTwo.system (Equiv.refl _) (finRotate n) (finRotate n)⁻¹

private def bundleLeft (n : ℕ) : List (Fin n ⊕ Fin n) := (List.finRange n).map Sum.inl

private def bundleRight (n : ℕ) : List (Fin n ⊕ Fin n) := (List.finRange n).reverse.map Sum.inr

private theorem finRange_formPerm (n : ℕ) : (List.finRange n).formPerm = finRotate n := by
  apply Equiv.ext
  intro i
  have h := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n)
    i.val (by simpa only [List.length_finRange] using i.isLt)
  simp only [List.getElem_finRange, List.length_finRange] at h
  have hf : (List.finRange n).formPerm i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := h
  rw [hf]
  apply Fin.ext
  simp [Fin.add_def]

private theorem bundle_rows (n : ℕ) :
    VertexRows (bundleSystem n).left [bundleLeft n, bundleRight n] := by
  have hl : VertexRows (finRotate n) [List.finRange n] := by
    refine ⟨by simpa using List.nodup_finRange n, fun d => by simp, ?_⟩
    intro row hrow d _
    rw [List.mem_singleton.mp hrow, finRange_formPerm]
  have hr : VertexRows (fun d => (finRotate n).symm d) [(List.finRange n).reverse] := by
    refine ⟨by simpa using List.nodup_reverse.mpr (List.nodup_finRange n), fun d => by simp, ?_⟩
    intro row hrow d _
    rw [List.mem_singleton.mp hrow, List.formPerm_reverse, finRange_formPerm]
    rfl
  exact hl.sum hr

theorem bundle_euler (n : ℕ) :
    (bundleSystem n).eulerPotential + n = 0 := by
  let r := finRotate n
  let small := BipartiteDegreeTwo.compressedSystem (Equiv.refl _) r r⁻¹
  have hf : Permutation.orbitCount ((bundleSystem n).left * (bundleSystem n).right) = n := by
    rw [show (bundleSystem n) = BipartiteDegreeTwo.system (Equiv.refl _) r r⁻¹ from rfl,
      BipartiteDegreeTwo.faceOrbitCount_eq]
    change Permutation.orbitCount (r * r⁻¹) = n
    simp [Permutation.orbitCount_one]
  have hv : Permutation.orbitCount (bundleSystem n).left = 2 * Permutation.orbitCount r := by
    change Permutation.orbitCount (Equiv.Perm.sumCongr r r⁻¹) = _
    rw [Permutation.orbitCount_sumCongr, Permutation.orbitCount_inv, two_mul]
  have hc : (bundleSystem n).componentCount = small.componentCount :=
    BipartiteDegreeTwo.componentCount_eq (Equiv.refl _) r r⁻¹
  have hcounts : small.componentCount = Permutation.orbitCount r := by
    rw [PermutationSystem.componentCount, ← Permutation.card_orbitQuotient]
    apply Nat.card_congr
    refine Quotient.congrRight fun d e => ?_
    refine ⟨fun _ => ?_, small.connected_of_left_sameCycle⟩
    exact SmallPresentationStatements.PermutationCycles.finRotate_sameCycle d e
  rw [PermutationSystem.eulerPotential, hc, hv, hf, hcounts]
  push_cast
  omega

theorem attach_vertex_rows {D : Type} [Fintype D] [DecidableEq D]
    (S : PermutationSystem D) {hub addition : List D} {rest : List (List D)}
    (hr : VertexRows S.left (hub :: addition :: rest))
    (hsep : ∀ a ∈ hub, ∀ b ∈ addition, ¬S.Connected a b) :
    ∃ J : PermutationSystem D, J.right = S.right ∧ J.eulerPotential = S.eulerPotential ∧
      VertexRows J.left ((hub ++ addition) :: rest) := by
  cases hub with
  | nil => exact ⟨S, rfl, rfl, hr.drop_empty_head⟩
  | cons a hub =>
      cases addition with
      | nil =>
          exact ⟨S, rfl, rfl, by
            rw [List.append_nil]
            exact (hr.perm (List.Perm.swap [] (a :: hub) rest)).drop_empty_head⟩
      | cons b addition =>
          exact ⟨S.swapLeft a b, rfl,
            S.eulerPotential_swapLeft_eq_of_not_connected
              (hsep a List.mem_cons_self b List.mem_cons_self), hr.join_heads⟩

private def payloadDartEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Bool where
  toFun
    | .inl i => (i, false)
    | .inr i => (i, true)
  invFun pair := if pair.2 then .inr pair.1 else .inl pair.1
  left_inv := by rintro (d | d) <;> rfl
  right_inv := by rintro ⟨i, b⟩; cases b <;> rfl

private def attachedDartEquiv (extra label : ℕ) :
    Dart c ⊕ (Fin extra ⊕ Fin extra) ≃ Dart (c.attachAtConstraintBoundary extra label) :=
  (Equiv.sumCongr (Equiv.refl _) (payloadDartEquiv extra)).trans
    ((Equiv.sumProdDistrib _ _ Bool).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool)))

private theorem attachedDartEquiv_old (extra label : ℕ) (d : Dart c) :
    c.attachedDartEquiv extra label (.inl d) = (Fin.castAdd extra d.1, d.2) := rfl

private theorem attachedDartEquiv_left (extra label : ℕ) (i : Fin extra) :
    c.attachedDartEquiv extra label (.inr (.inl i)) = (Fin.natAdd c.edgeCount i, false) := rfl

private theorem attachedDartEquiv_right (extra label : ℕ) (i : Fin extra) :
    c.attachedDartEquiv extra label (.inr (.inr i)) = (Fin.natAdd c.edgeCount i, true) := rfl

private theorem attachedRows_perm (extra label : ℕ)
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false) :
    let oldHub := c.legs.reverse.map Sum.inl
    let extraHub := (bundleLeft extra).map Sum.inr
    let oldRows := c.vertexDartRows.map (List.map Sum.inl)
    let out := (bundleRight extra).map Sum.inr
    let t := c.attachAtConstraintBoundary extra label
    let e := c.attachedDartEquiv extra label
    (((oldHub ++ extraHub) :: (oldRows ++ [out])).map (List.map e)).Perm
      (t.legs.reverse :: t.vertexDartRows) := by
  let t := c.attachAtConstraintBoundary extra label
  let e := c.attachedDartEquiv extra label
  let tag (side : Bool) (d : Fin (c.edgeCount + extra)) : Dart t := (d, side)
  let liftRows (side : Bool) (rows : List (Row c.edgeCount)) : List (List (Dart t)) :=
    (rows.map (c.rowLift extra)).map (fun r => r.ports.map (tag side))
  have hhub : (c.legs.reverse.map Sum.inl).map e =
      (c.boundaryPorts.map (Fin.castAdd extra)).map (tag false) := by
    simp only [boundaryPorts, List.map_map]
    apply List.map_congr_left
    intro d hd
    have hm := List.mem_reverse.mp hd
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hfalse : d.2 = false := (congrArg Prod.snd hi).symm.trans (hside i)
    change (Fin.castAdd extra d.1, d.2) = (Fin.castAdd extra d.1, false)
    rw [hfalse]
  have hmore : ((bundleLeft extra).map Sum.inr).map e = (c.payloadPorts extra).map (tag false) := by
    rw [bundleLeft, payloadPorts, List.map_map, List.map_map, List.map_map]
    rfl
  have hother : (c.vertexDartRows.map (List.map Sum.inl)).map (List.map e) =
      liftRows false c.left ++ liftRows true c.right := by
    simp only [vertexDartRows, liftRows, rowLift, List.map_append, List.map_map, Function.comp_def]
    rfl
  have hout : ((bundleRight extra).map Sum.inr).map e = t.legs.reverse := by
    simp only [bundleRight, t, attachAtConstraintBoundary, payloadPorts,
      List.map_map, List.map_reverse, Function.comp_def]
    rfl
  have hall : t.vertexDartRows =
      ((c.hubRow extra label).ports.map (tag false)) :: liftRows false c.left ++ liftRows true c.right :=
    rfl
  change (((c.legs.reverse.map Sum.inl ++ (bundleLeft extra).map Sum.inr) ::
    ((c.vertexDartRows.map (List.map Sum.inl)) ++ [(bundleRight extra).map Sum.inr])).map
      (List.map e)).Perm (t.legs.reverse :: t.vertexDartRows)
  simp only [List.map_cons, List.map_append, List.map_nil, hhub, hmore, hother, hout, hall,
    hubRow]
  rw [← List.map_append]
  simpa only [List.cons_append, List.append_assoc] using
    (List.perm_append_singleton t.legs.reverse
      (((c.boundaryPorts.map (Fin.castAdd extra)) ++ c.payloadPorts extra).map (tag false) ::
        (liftRows false c.left ++ liftRows true c.right)))

/-- A switch attached along the marked boundary is planar. The new spokes
belong to the face at the marked corner. -/
theorem attachAtConstraintBoundary_isPlane {K : Type} {q : ℕ} {palette : Palette K q}
    (h : c.WellFormed palette) (hp : c.IsPlane)
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false)
    (extra label : ℕ) (hhub : (c.hubRow extra label).Valid palette.left) :
    (c.attachAtConstraintBoundary extra label).IsPlane := by
  let t := c.attachAtConstraintBoundary extra label
  let ht := c.attachAtConstraintBoundary_wellFormed h hside extra label hhub
  let S := (c.codeSystem h).sum (bundleSystem extra)
  let oldHub : List (Dart c ⊕ (Fin extra ⊕ Fin extra)) := c.legs.reverse.map Sum.inl
  let extraHub : List (Dart c ⊕ (Fin extra ⊕ Fin extra)) := (bundleLeft extra).map Sum.inr
  let oldRows : List (List (Dart c ⊕ (Fin extra ⊕ Fin extra))) :=
    c.vertexDartRows.map (List.map Sum.inl)
  let out : List (Dart c ⊕ (Fin extra ⊕ Fin extra)) := (bundleRight extra).map Sum.inr
  have hr : VertexRows S.left (oldHub :: (oldRows ++ [extraHub, out])) :=
    (c.closedDartRows_vertexRows h).sum (bundle_rows extra)
  have hreorder := hr.perm ((List.perm_middle (a := extraHub) (l₁ := oldRows)
    (l₂ := [out])).cons oldHub)
  have hsep : ∀ a ∈ oldHub, ∀ b ∈ extraHub, ¬S.Connected a b := by
    intro a ha b hb hcon
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact (PermutationSystem.sum_connected_iff (c.codeSystem h) (bundleSystem extra) _ _).mp hcon
  obtain ⟨J, hjpair, hjeuler, hjrows⟩ := attach_vertex_rows S hreorder hsep
  have heuler : J.eulerPotential + t.edgeCount = 0 := by
    rw [hjeuler, PermutationSystem.eulerPotential_sum]
    have hb := c.codeSystem_euler h hp
    have he := bundle_euler extra
    change (c.codeSystem h).eulerPotential + (bundleSystem extra).eulerPotential +
      ((c.edgeCount + extra : ℕ) : ℤ) = 0
    push_cast
    omega
  let e := c.attachedDartEquiv extra label
  let r := e.permCongr J.left
  have he (x) : e (J.left x) = r (e x) := by
    change e (J.left x) = e (J.left (e.symm (e x)))
    rw [Equiv.symm_apply_apply]
  have htarget := (hjrows.map_equiv e he).perm (c.attachedRows_perm extra label hside)
  have hrot := htarget.rotation_eq (t.closedDartRows_vertexRows ht)
  let map := t.toMapCode ht
  let hw := t.toMapCode_wellFormed ht
  let iso : J.Isomorphism (map.componentPermutationSystem hw) := by
    refine ⟨e.trans t.dartNumber, ?_, ?_⟩
    · intro x
      change t.dartNumber (e (J.left x)) = (t.toMapCode ht).rotation (t.dartNumber (e x))
      rw [t.toMapCode_rotation ht, ← hrot, he]
    · intro x
      change t.dartNumber (e (J.right x)) = (t.toMapCode ht).pairing (t.dartNumber (e x))
      rw [t.toMapCode_pairing ht, hjpair]
      rcases x with d | (i | i)
      · rcases d with ⟨d, b⟩
        cases b <;> rfl
      · rfl
      · rfl
  apply (t.isPlane_iff_toMapCode ht).mpr
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero hw).mpr
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hw, ← iso.eulerPotential_eq]
  exact (t.toMapCode_edgeCount ht).symm ▸ heuler

section Values

variable {K : Type} [CommSemiring K] {q : ℕ}

/-- Split the state of an attached code into its old edges and its new
boundary spokes. -/
def attachedAssignment (extra : ℕ) :
    (Fin (c.edgeCount + extra) → Fin q) ≃
      (Fin c.edgeCount → Fin q) × (Fin extra → Fin q) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem attachedAssignment_old (extra : ℕ)
    (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) (d : Fin c.edgeCount) :
    (c.attachedAssignment extra).symm a (Fin.castAdd extra d) = a.1 d := by
  have hf : Fin.castAdd extra d = finSumFinEquiv (Sum.inl d) := rfl
  change Sum.elim a.1 a.2 (finSumFinEquiv.symm (Fin.castAdd extra d)) = _
  rw [hf, Equiv.symm_apply_apply]
  rfl

theorem attachedAssignment_new (extra : ℕ)
    (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) (d : Fin extra) :
    (c.attachedAssignment extra).symm a (Fin.natAdd c.edgeCount d) = a.2 d := by
  have hf : Fin.natAdd c.edgeCount d = finSumFinEquiv (Sum.inr d) := rfl
  change Sum.elim a.1 a.2 (finSumFinEquiv.symm (Fin.natAdd c.edgeCount d)) = _
  rw [hf, Equiv.symm_apply_apply]
  rfl

private theorem rowValue_rowLift (extra : ℕ) (side : List (Signature K q))
    (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) (row : Row c.edgeCount) :
    rowValue side ((c.attachedAssignment extra).symm a) (c.rowLift extra row) =
      rowValue side a.1 row :=
  (rowValue_mapEdges _ _ side row).trans
    (congrArg (fun state => rowValue side state row) (funext (c.attachedAssignment_old extra a)))

private theorem structuralValue_rowLift (extra : ℕ) (p : Palette K q)
    (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) (row : Row c.edgeCount) :
    structuralValue p ((c.attachedAssignment extra).symm a) (c.rowLift extra row) =
      structuralValue p a.1 row :=
  (structuralValue_mapEdges _ _ p row).trans
    (congrArg (fun state => structuralValue p state row) (funext (c.attachedAssignment_old extra a)))

private theorem attachedWeight (extra label : ℕ) (p : Palette K q)
    (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) :
    (c.attachAtConstraintBoundary extra label).weight p ((c.attachedAssignment extra).symm a) =
      c.weight p a.1 * rowValue p.left ((c.attachedAssignment extra).symm a) (c.hubRow extra label) := by
  unfold Code.weight
  simp only [attachAtConstraintBoundary, List.map_cons, List.map_map, Function.comp_def,
    c.rowValue_rowLift, c.structuralValue_rowLift, List.prod_cons]
  ac_rfl

def readBoundary {V : Type*} (a : Fin c.edgeCount → V) : Fin c.legs.length → V :=
  fun i => a (c.legs.get i).1

theorem rowValue_of_signature (side : List (Signature K q)) (r : Row c.edgeCount)
    (state : Fin c.edgeCount → Fin q) (i : Fin side.length) {S : Signature K q}
    (hi : r.label = i.val) (hS : side.get i = S) (hports : r.ports.length = S.arity) :
    rowValue side state r = S.table (fun j => state (r.ports.get (j.cast hports.symm))) := by
  rcases i with ⟨i, hi₀⟩
  rcases r with ⟨label, ports⟩
  change label = i at hi
  subst label
  subst S
  simp only [rowValue, dite_eq_left hi₀, dite_eq_left hports]
  rfl

/-- The hub sees the old boundary in reverse order, then the new spokes in order. -/
theorem hubRow_input_words {n : ℕ} (width : c.legs.length = n) (extra label : ℕ)
    (a : Fin c.edgeCount → Fin q) (b : Fin extra → Fin q) :
    let state := (c.attachedAssignment extra).symm (a, b)
    let hports := (c.hubRow_ports_length extra label).trans (congrArg (· + extra) width)
    List.ofFn (fun i : Fin (n + extra) => state ((c.hubRow extra label).ports.get (i.cast hports.symm))) =
      (List.ofFn (c.readBoundary a)).reverse ++ List.ofFn b := by
  let state := (c.attachedAssignment extra).symm (a, b)
  let hports := (c.hubRow_ports_length extra label).trans (congrArg (· + extra) width)
  calc
    _ = (c.hubRow extra label).ports.map state := by
      apply List.ext_getElem (by simp [hports])
      intro j hj hj'
      simp [state]
    _ = (c.legs.reverse.map (fun leg => a leg.1)) ++ (List.finRange extra).map b := by
      simp only [hubRow, boundaryPorts, payloadPorts, List.map_append, List.map_map, Function.comp_def,
        state, c.attachedAssignment_old, c.attachedAssignment_new]
    _ = _ := by
      rw [List.map_reverse, List.ofFn_eq_map (f := b)]
      exact congrArg (fun xs : List (Fin q) => xs.reverse ++ (List.finRange extra).map b)
        (List.ofFn_getElem_eq_map c.legs (fun leg => a leg.1)).symm

/-- The tensor of an attached code contracts the previous ports against
the hub tensor, with the new boundary spokes in payload order. -/
theorem attachAtConstraintBoundary_value (extra label : ℕ) (p : Palette K q)
    (H : (Fin c.legs.length → Fin q) → (Fin extra → Fin q) → K)
    (hhub : ∀ (a : Fin c.edgeCount → Fin q) (b : Fin extra → Fin q),
      rowValue p.left ((c.attachedAssignment extra).symm (a, b)) (c.hubRow extra label) =
        H (c.readBoundary a) b)
    (output : Fin (c.attachAtConstraintBoundary extra label).legs.length → Fin q) :
    gadgetValue p (c.attachAtConstraintBoundary extra label) output =
      ∑ input : Fin c.legs.length → Fin q, gadgetValue p c input *
        H input (output ∘ (finCongr (c.attachAtConstraintBoundary_legs_length extra label)).symm) := by
  classical
  let t := c.attachAtConstraintBoundary extra label
  let width := finCongr (c.attachAtConstraintBoundary_legs_length extra label)
  let y := output ∘ width.symm
  have hpin (a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q)) :
      (∀ i, (c.attachedAssignment extra).symm a (t.legs.get i).1 = output i) ↔ a.2 = y := by
    constructor
    · intro h
      funext i
      have hi := h (width.symm i)
      have hp : (t.legs.get (width.symm i)).1 = Fin.natAdd c.edgeCount i := by
        rw [c.attachAtConstraintBoundary_legs_get]
        exact congrArg (Fin.natAdd c.edgeCount) (width.apply_symm_apply i)
      rw [hp, c.attachedAssignment_new] at hi
      exact hi
    · intro h i
      have hp : (t.legs.get i).1 = Fin.natAdd c.edgeCount (width i) :=
        congrArg Prod.fst (c.attachAtConstraintBoundary_legs_get extra label i)
      rw [hp, c.attachedAssignment_new, h]
      exact congrArg output (width.symm_apply_apply i)
  calc
    _ = ∑ a : (Fin c.edgeCount → Fin q) × (Fin extra → Fin q),
        if a.2 = y then t.weight p ((c.attachedAssignment extra).symm a) else 0 := by
      let f (state : Fin (c.edgeCount + extra) → Fin q) :=
        if ∀ i, state (t.legs.get i).1 = output i then t.weight p state else 0
      change (∑ state, f state) = _
      calc
        _ = ∑ a, f ((c.attachedAssignment extra).symm a) :=
          (Equiv.sum_comp (c.attachedAssignment extra).symm f).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [f, hpin]
    _ = ∑ a : Fin c.edgeCount → Fin q, t.weight p ((c.attachedAssignment extra).symm (a, y)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb
        exact ite_eq_right hb
      · simp
    _ = ∑ a : Fin c.edgeCount → Fin q, c.weight p a * H (c.readBoundary a) y := by
      simp only [t, c.attachedWeight, hhub]
    _ = ∑ a : Fin c.edgeCount → Fin q, ∑ input : Fin c.legs.length → Fin q,
        (if ∀ i, a (c.legs.get i).1 = input i then c.weight p a else 0) * H input y := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      rw [Finset.sum_eq_single (c.readBoundary a)]
      · simp only [readBoundary, implies_true, ↓reduceIte]
      · intro x _ hx
        have hn : ¬∀ i, a (c.legs.get i).1 = x i := fun hh => hx (funext hh).symm
        rw [ite_eq_right hn, zero_mul]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [gadgetValue, Finset.sum_mul, y, width]

end Values

end Code

namespace Network.Caps

variable {A Γ : Type} {q : ℕ}

/-- The tensor product with a literal word tile on the initial ports. -/
noncomputable def tiledSwitch (L : Lettering q Γ) (colour : A → Fin q) (word : List A)
    {extra : ℕ} (payload : (Fin extra → Fin q) → Qbar) : Signature Qbar q where
  arity := word.length + extra
  table := fun state =>
    (∏ i : Fin word.length, L.letter (colour (word.get i)) (state (Fin.castAdd extra i))) *
      payload (state ∘ Fin.natAdd word.length)

private theorem list_get_eq_of_getElem? {V : Type*} (xs : List V) (i : Fin xs.length) (x : V)
    (h : xs[i.val]? = some x) : xs.get i = x :=
  Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans h)

namespace NumberedPicture

variable {dual : A → A} {allowed : Set (List A)} {word : List A}
variable (P : NumberedPicture dual allowed word)
variable (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ)

private theorem hubDarts_length : P.hubDarts.length = word.length := by
  simpa only [List.length_map] using congrArg List.length P.hub_word

private theorem cap_boundaryPorts :
    (P.capCode tileLabel wireLabel).boundaryPorts = P.hubDarts := by
  simp only [Code.boundaryPorts, capCode, ← List.map_reverse, List.reverse_reverse, List.map_map]
  exact congrFun List.map_id_fun _

private theorem cap_hubPorts (extra label : ℕ) :
    ((P.capCode tileLabel wireLabel).hubRow extra label).ports =
      (P.hubDarts.map (Fin.castAdd extra)) ++ (List.finRange extra).map (Fin.natAdd P.map.dartCount) := by
  exact congrArg (fun ports : List (Fin P.map.dartCount) =>
    ports.map (Fin.castAdd extra) ++ (List.finRange extra).map (Fin.natAdd P.map.dartCount))
      (P.cap_boundaryPorts tileLabel wireLabel)

private theorem cap_hubPort_word (extra label : ℕ)
    (hports : ((P.capCode tileLabel wireLabel).hubRow extra label).ports.length = word.length + extra)
    (i : Fin word.length) :
    ((P.capCode tileLabel wireLabel).hubRow extra label).ports.get
       ((Fin.castAdd extra i).cast hports.symm) =
      Fin.castAdd extra (P.hubDarts.get (i.cast P.hubDarts_length.symm)) := by
  apply list_get_eq_of_getElem?
  have hi : i.val < P.hubDarts.length := (i.cast P.hubDarts_length.symm).isLt
  change (((P.capCode tileLabel wireLabel).hubRow extra label).ports)[i.val]? = _
  calc
    _ = ((P.hubDarts.map (Fin.castAdd extra)) ++
        (List.finRange extra).map (Fin.natAdd P.map.dartCount))[i.val]? :=
      congrArg (fun ports : List (Fin (P.map.dartCount + extra)) => ports[i.val]?)
        (P.cap_hubPorts tileLabel wireLabel extra label)
    _ = _ := by
      rw [List.getElem?_append_left (by simpa only [List.length_map] using hi),
        List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl

private theorem cap_hubPort_payload (extra label : ℕ)
    (hports : ((P.capCode tileLabel wireLabel).hubRow extra label).ports.length = word.length + extra)
    (i : Fin extra) :
    ((P.capCode tileLabel wireLabel).hubRow extra label).ports.get
       ((Fin.natAdd word.length i).cast hports.symm) =
      Fin.natAdd P.map.dartCount i := by
  apply list_get_eq_of_getElem?
  change (((P.capCode tileLabel wireLabel).hubRow extra label).ports)[word.length + i.val]? = _
  calc
    _ = ((P.hubDarts.map (Fin.castAdd extra)) ++
        (List.finRange extra).map (Fin.natAdd P.map.dartCount))[word.length + i.val]? :=
      congrArg (fun ports : List (Fin (P.map.dartCount + extra)) => ports[word.length + i.val]?)
        (P.cap_hubPorts tileLabel wireLabel extra label)
    _ = _ := by
      rw [List.getElem?_append_right (by simp only [List.length_map, P.hubDarts_length]; omega),
        List.length_map, P.hubDarts_length, Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt),
        List.getElem_finRange]
      rfl

private theorem cap_boundaryTile_word (L : Lettering q Γ) (colour : A → Fin q)
    (a : Fin P.map.dartCount → Fin q) :
    boundaryTile L (P.capCode tileLabel wireLabel) (P.capLetters tileLabel wireLabel colour)
        ((P.capCode tileLabel wireLabel).readBoundary a) =
      ∏ i : Fin word.length,
        L.letter (colour (word.get i)) (a (P.hubDarts.get (i.cast P.hubDarts_length.symm))) := by
  let c := P.capCode tileLabel wireLabel
  let f (d : Fin P.map.dartCount) := L.letter (colour (P.letter d)) (a d)
  let e := finCongr P.hubDarts_length
  have hx (i : Fin P.hubDarts.length) : word.get (e i) = P.letter (P.hubDarts.get i) := by
    have he := congrArg (fun l : List A => l[i.val]?) P.hub_word
    have hi : i.val < word.length := (e i).isLt
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi] at he
    exact (Option.some.inj he).symm
  calc
    _ = (c.legs.map (fun leg => f leg.1)).prod := Fin.prod_univ_fun_getElem _ _
    _ = (P.hubDarts.map f).prod := by
      change ((P.hubDarts.reverse.map (fun d => (d, false))).map (fun leg => f leg.1)).prod = _
      rw [List.map_map]
      change (P.hubDarts.reverse.map f).prod = _
      rw [List.map_reverse, List.prod_reverse]
    _ = ∏ j : Fin P.hubDarts.length, f (P.hubDarts.get j) := (Fin.prod_univ_fun_getElem _ _).symm
    _ = _ := by
      rw [← Equiv.prod_comp e.symm (fun j => f (P.hubDarts.get j))]
      apply Finset.prod_congr rfl
      intro i _
      have he := (hx (e.symm i))
      rw [e.apply_symm_apply] at he
      change f (P.hubDarts.get (e.symm i)) =
        L.letter (colour (word.get i)) (a (P.hubDarts.get (e.symm i)))
      rw [he]

private theorem cap_hubRow_value {extra : ℕ} (L : Lettering q Γ) (colour : A → Fin q)
    (palette : Palette Qbar q) (payload : (Fin extra → Fin q) → Qbar)
    (label : Fin palette.left.length)
    (hlabel : palette.left.get label = tiledSwitch L colour word payload)
    (a : Fin (P.capCode tileLabel wireLabel).edgeCount → Fin q) (b : Fin extra → Fin q) :
    rowValue palette.left
        (((P.capCode tileLabel wireLabel).attachedAssignment extra).symm (a, b))
        ((P.capCode tileLabel wireLabel).hubRow extra label.val) =
      boundaryTile L (P.capCode tileLabel wireLabel) (P.capLetters tileLabel wireLabel colour)
        ((P.capCode tileLabel wireLabel).readBoundary a) * payload b := by
  let c := P.capCode tileLabel wireLabel
  let state := (c.attachedAssignment extra).symm (a, b)
  have harity : (c.hubRow extra label.val).ports.length = word.length + extra := by
    rw [c.hubRow_ports_length, P.capCode_legs_length]
  have hrow := Code.rowValue_of_signature (c.attachAtConstraintBoundary extra label.val)
    palette.left (c.hubRow extra label.val) state label rfl hlabel harity
  calc
    _ = _ := hrow
    _ = (∏ i : Fin word.length,
          L.letter (colour (word.get i)) (a (P.hubDarts.get (i.cast P.hubDarts_length.symm)))) *
        payload b := by
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro i _
        apply congrArg (L.letter (colour (word.get i)))
        exact (congrArg state (P.cap_hubPort_word tileLabel wireLabel extra label.val harity i)).trans
          (c.attachedAssignment_old extra (a, b) _)
      · apply congrArg payload
        funext i
        exact (congrArg state (P.cap_hubPort_payload tileLabel wireLabel extra label.val harity i)).trans
          (c.attachedAssignment_new extra (a, b) i)
    _ = _ := congrArg (· * payload b) (P.cap_boundaryTile_word tileLabel wireLabel L colour a).symm

/-- A plane network realizes the remaining tensor of a capped switch
up to a nonzero scalar and has only exposed structural ends. -/
theorem attached_cap_realizes {extra : ℕ} (L : Lettering q Γ) (colour : A → Fin q)
    (palette : Palette Qbar q) (payload : (Fin extra → Fin q) → Qbar)
    (label : Fin palette.left.length)
    (hlabel : palette.left.get label = tiledSwitch L colour word payload)
    (h : (P.capCode tileLabel wireLabel).WellFormed palette)
    (htiles : ∀ row ∈ (P.capCode tileLabel wireLabel).left, row.listedTensor palette.left =
      L.tile (row.onPorts (P.capLetters tileLabel wireLabel colour)))
    (hwires : ∀ row ∈ (P.capCode tileLabel wireLabel).right,
      (P.capCode tileLabel wireLabel).structuralFactor L palette row
        (P.capLetters tileLabel wireLabel colour) ≠ 0) :
    let c := P.capCode tileLabel wireLabel
    let t := c.attachAtConstraintBoundary extra label.val
    t.WellFormed palette ∧ t.IsPlane ∧
      (∀ i : Fin t.legs.length, (t.legs.get i).2 = true) ∧
      ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
        gadgetValue palette t output = scalar *
          payload (output ∘ (finCongr (c.attachAtConstraintBoundary_legs_length extra label.val)).symm) := by
  let c := P.capCode tileLabel wireLabel
  let t := c.attachAtConstraintBoundary extra label.val
  have harity : (c.hubRow extra label.val).ports.length = (palette.left.get label).arity := by
    rw [hlabel, c.hubRow_ports_length, P.capCode_legs_length]
    rfl
  have hvalid : (c.hubRow extra label.val).Valid palette.left := ⟨label.isLt, harity⟩
  have hside := P.capCode_legs_side tileLabel wireLabel
  have hwell := c.attachAtConstraintBoundary_wellFormed h hside extra label.val hvalid
  have hplane := c.attachAtConstraintBoundary_isPlane h
    (P.capCode_isPlane tileLabel wireLabel h) hside extra label.val hvalid
  refine ⟨hwell, hplane, fun i => congrArg Prod.snd
    (c.attachAtConstraintBoundary_legs_get extra label.val i), ?_⟩
  obtain ⟨scalar, hscalar, hvalue⟩ := P.capCode_capping_value tileLabel wireLabel L palette colour
    h htiles hwires payload
  refine ⟨scalar, hscalar, ?_⟩
  intro output
  rw [c.attachAtConstraintBoundary_value extra label.val palette
    (fun a b => boundaryTile L c (P.capLetters tileLabel wireLabel colour) a * payload b)
    (P.cap_hubRow_value tileLabel wireLabel L colour palette payload label hlabel)]
  simp_rw [← mul_assoc]
  exact hvalue _

end NumberedPicture

end Network.Caps

end Undec
