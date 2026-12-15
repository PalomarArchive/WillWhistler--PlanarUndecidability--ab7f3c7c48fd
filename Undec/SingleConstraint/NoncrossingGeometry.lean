module

public import Undec.Network.Pictures
public import Undec.SingleConstraint.NoncrossingPartitions
public import Undec.Core.Holant.Source.PermutationEulerPairRemovalPlane
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingSwapBalance
public import Undec.Core.Holant.Source.PermutationInjectiveOrbitSemiconjugacy
public import Undec.Core.Holant.Source.PermutationMarkedWordDropSuffix

/-! A plane rotation map cannot have four alternating spokes to two vertices. -/

@[expose] public section

namespace Undec.SingleConstraint

open Core.Holant.Source Core.Holant.Source.Permutation Network
open Equiv Equiv.Perm

local notation "orbitCount" => Core.Holant.Source.Permutation.orbitCount

private theorem firstReturnOnMarked_sublist {α : Type*} [DecidableEq α]
    (r : Equiv.Perm α) {full small : List α} (hn : full.Nodup) (hs : small.Sublist full)
    (ret : FirstReturnOnMarked r {x | x ∈ full} full.formPerm) :
    FirstReturnOnMarked r {x | x ∈ small} small.formPerm := by
  generalize sizeEq : full.length = size
  induction size using Nat.strong_induction_on generalizing full with
  | h size ih =>
    by_cases same : small = full
    · exact same ▸ ret
    have extra : ∃ x ∈ full, x ∉ small := by
      by_contra! subset
      exact same (hs.eq_of_length_le (hn.subperm subset).length_le)
    obtain ⟨x, hx, hx'⟩ := extra
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
    let rotated := x :: post ++ pre
    have rotate : (pre ++ x :: post) ~r rotated := List.isRotated_append
    have hnRotated := rotate.perm.nodup_iff.mp hn
    have word : (pre ++ x :: post).formPerm = rotated.formPerm := List.formPerm_eq_of_isRotated hn rotate
    have sets : {y | y ∈ pre ++ x :: post} = {y | y ∈ rotated} :=
      Set.ext fun y => rotate.perm.mem_iff
    rw [sets, word] at ret
    have removed := FirstReturnOnMarked.dropHead_formPerm r x (post ++ pre) hnRotated ret
    have rotateRest : (pre ++ post) ~r (post ++ pre) := List.isRotated_append
    have erase : (pre ++ x :: post).erase x = pre ++ post := by
      rw [List.erase_append_right (x :: post) ((List.disjoint_of_nodup_append hn).symm (by simp))]
      simp
    have hnRest : (pre ++ post).Nodup := erase ▸ List.erase_sublist.nodup hn
    have setsRest : {y | y ∈ pre ++ post} = {y | y ∈ post ++ pre} :=
      Set.ext fun y => rotateRest.perm.mem_iff
    rw [← setsRest, ← List.formPerm_eq_of_isRotated hnRest rotateRest] at removed
    have hsRest := hs.erase x
    rw [List.erase_of_not_mem hx', erase] at hsRest
    have less : (pre ++ post).length < size := by
      simp only [List.length_append, List.length_cons] at sizeEq ⊢
      omega
    exact ih _ less hnRest hsRest removed rfl

private theorem pair_sublist_or_reverse {α : Type*} {a b : α} (ne : a ≠ b) :
    ∀ {l : List α}, a ∈ l → b ∈ l → [a, b].Sublist l ∨ [b, a].Sublist l := by
  intro l
  induction l with
  | nil => simp
  | cons x tail ih =>
    intro ha hb
    rcases List.mem_cons.mp ha with eq | haTail
    · subst x
      have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl ((List.singleton_sublist.mpr hb').cons_cons _)
    rcases List.mem_cons.mp hb with eq | hbTail
    · subst x
      have htail : [a].Sublist tail := List.singleton_sublist.mpr haTail
      exact Or.inr (htail.cons_cons b)
    exact (ih haTail hbTail).imp (List.Sublist.cons _) (List.Sublist.cons _)

private theorem firstReturn_vertexRow {α : Type*} [DecidableEq α]
    {r : Equiv.Perm α} {rows : List (List α)} (h : VertexRows r rows)
    {row : List α} (hr : row ∈ rows) : FirstReturnOnMarked r {x | x ∈ row} row.formPerm := by
  intro x hx
  exact ⟨1, Nat.one_pos, by simpa only [pow_one] using (h.follows row hr x hx).symm,
    fun n hn hlt => by omega⟩

private theorem firstReturn_vertexRow_pair {α : Type*} [DecidableEq α]
    {r : Equiv.Perm α} {rows : List (List α)} (h : VertexRows r rows)
    {row : List α} (hr : row ∈ rows) {a b : α} (ha : a ∈ row) (hb : b ∈ row) (ne : a ≠ b) :
    FirstReturnOnMarked r {x | x ∈ [a,b]} [a,b].formPerm := by
  have ret := firstReturn_vertexRow h hr
  have hn := (List.nodup_flatten.mp h.nodup).1 row hr
  rcases pair_sublist_or_reverse ne ha hb with hsub | hsub
  · exact firstReturnOnMarked_sublist r hn hsub ret
  · have sets : {x | x ∈ [b,a]} = {x | x ∈ [a,b]} := Set.ext (fun x => by simp [or_comm])
    have small := firstReturnOnMarked_sublist r hn hsub ret
    rw [sets, List.formPerm_pair, Equiv.swap_comm b a, ← List.formPerm_pair] at small
    exact small

private theorem pow_mem_vertexRow {α : Type*} [DecidableEq α]
    {r : Equiv.Perm α} {rows : List (List α)} (h : VertexRows r rows) {row : List α}
    (hr : row ∈ rows) {x : α} (hx : x ∈ row) (n : ℕ) : (r ^ n) x ∈ row := by
  induction n with
  | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← h.follows row hr _ ih]
    exact List.formPerm_apply_mem_of_mem ih

private theorem firstReturnOnEmbedding_of_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : Equiv.Perm α} {s : Equiv.Perm β} {rows : List (List α)} {small : List (List β)}
    (h : VertexRows r rows) (hs : VertexRows s small) (e : β ↪ α)
    (cert : ∀ row ∈ small, ∃ big ∈ rows, (∀ i, e i ∈ big ↔ i ∈ row) ∧
      FirstReturnOnMarked r {x | x ∈ row.map e} (row.map e).formPerm) :
    FirstReturnOnEmbedding r s e := by
  intro i
  obtain ⟨row, hr, hi⟩ := List.mem_flatten.mp (hs.covers i)
  obtain ⟨big, hb, mem, ret⟩ := cert row hr
  obtain ⟨n, hn, endEq, avoid⟩ := ret (e i) (List.mem_map_of_mem hi)
  refine ⟨n, hn, ?_, ?_⟩
  · rw [endEq, formPerm_map_apply_of_mem _ _ (((List.nodup_flatten.mp hs.nodup).1 row hr).map e.injective)
      _ hi, hs.follows row hr i hi]
  · intro k hk hlt j eq
    have hstay := pow_mem_vertexRow h hb ((mem i).mpr hi) k
    exact avoid k hk hlt (eq.symm ▸ List.mem_map_of_mem ((mem j).mp (eq ▸ hstay)))

private def alternatingRows : List (List (Fin 8)) := [[0,1,2,3], [4,5], [6,7]]

private def alternatingRotation : Equiv.Perm (Fin 8) :=
  ([0,1,2,3] : List (Fin 8)).formPerm * Equiv.swap 4 5 * Equiv.swap 6 7

private theorem alternatingRotation_vertexRows : VertexRows alternatingRotation alternatingRows := by
  refine ⟨by decide, by decide, ?_⟩
  intro row hrow
  simp only [alternatingRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> decide

private def spokePacket : List (Fin 8 × Fin 8) := [(0,4), (1,6), (2,5)]

private def fullSpokePacket : List (Fin 8 × Fin 8) := spokePacket ++ [(3,7)]

private theorem compact_orbit_change :
    orbitCount (swapFoldFrom alternatingRotation fullSpokePacket) + 1 =
      orbitCount (swapFoldFrom alternatingRotation spokePacket) := by
  rw [← countOrbits_eq_orbitCount _ (swapFoldFrom alternatingRotation fullSpokePacket) (fun _ => rfl),
    ← countOrbits_eq_orbitCount _ (swapFoldFrom alternatingRotation spokePacket) (fun _ => rfl)]
  decide

private theorem spokeFold_viaEmbedding {α : Type*} [DecidableEq α] (e : Fin 8 ↪ α)
    (packet : List (Fin 8 × Fin 8)) :
    swapFoldFrom 1 (packet.map fun pair => (e pair.1, e pair.2)) = (swapFoldFrom 1 packet).viaEmbedding e := by
  ext x
  by_cases inside : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := inside
    rw [Equiv.Perm.viaEmbedding_apply]
    exact swapFoldFrom_map_semiconjugacy 1 1 e e.injective (fun _ => rfl) packet i
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ inside]
    apply swapFoldFrom_apply_of_avoids _ _ _ _ rfl
    intro pair hp
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨fun eq => inside ⟨entry.1, eq.symm⟩, fun eq => inside ⟨entry.2, eq.symm⟩⟩

private theorem orbitCount_mul_comm {α : Type*} [Fintype α] [DecidableEq α] (r p : Equiv.Perm α) :
    orbitCount (r * p) = orbitCount (p * r) := by
  simpa [mul_assoc] using orbitCount_conj (p * r) r

private theorem plane_map_euler (M : MapCode) (plane : M.IsPlanar) :
    let r := M.rotationPermutation plane.1
    let p := M.pairingPermutation plane.1
    (orbitCount r : ℤ) + (orbitCount (r * p) : ℤ) - (p.support.card / 2 : ℕ) =
      2 * ((eulerComponentSystem r p).componentCount : ℤ) := by
  let r := M.rotationPermutation plane.1
  let p := M.pairingPermutation plane.1
  change (orbitCount r : ℤ) + (orbitCount (r * p) : ℤ) - (p.support.card / 2 : ℕ) =
    2 * ((eulerComponentSystem r p).componentCount : ℤ)
  have support : p.support = Finset.univ := by
    ext i
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact plane.1.2.2 i
  have edgeCard : p.support.card / 2 = M.edgeCount := by simp [support, MapCode.edgeCount]
  rw [edgeCard]
  have balance := (M.isPlanar_iff_componentEulerMeasure_eq_zero plane.1).mp plane
  rw [M.componentEulerMeasure_eq_eulerPotential_add_edgeCount plane.1] at balance
  change 2 * ((eulerComponentSystem r p).componentCount : ℤ) -
    (orbitCount r : ℤ) - (orbitCount (r * p) : ℤ) + (M.edgeCount : ℤ) = 0 at balance
  omega

private theorem alternatingReturn_contradiction (M : MapCode) (plane : M.IsPlanar)
    (e : Fin 8 ↪ Fin M.dartCount)
    (ret : FirstReturnOnEmbedding (M.rotationPermutation plane.1) alternatingRotation e)
    (pairs : ∀ i, M.pairing (e i) = e (swapFoldFrom 1 fullSpokePacket i)) : False := by
  let r := M.rotationPermutation plane.1
  let p := M.pairingPermutation plane.1
  let σ : Equiv.Perm (Fin M.dartCount) := Equiv.swap (e 3) (e 7)
  let p₀ := swapFoldFrom 1 (spokePacket.map fun pair => (e pair.1, e pair.2))
  let p₁ := swapFoldFrom 1 (fullSpokePacket.map fun pair => (e pair.1, e pair.2))
  have hp₁ : p₁ = σ * p₀ := rfl
  have beforeMap := spokeFold_viaEmbedding e spokePacket
  have afterMap := spokeFold_viaEmbedding e fullSpokePacket
  have beforeApply (i : Fin 8) : p₀ (e i) = e (swapFoldFrom 1 spokePacket i) :=
    (congrArg (fun P : Equiv.Perm (Fin M.dartCount) => P (e i)) beforeMap).trans
      (Equiv.Perm.viaEmbedding_apply _ _ _)
  have afterApply (i : Fin 8) : p₁ (e i) = e (swapFoldFrom 1 fullSpokePacket i) :=
    (congrArg (fun P : Equiv.Perm (Fin M.dartCount) => P (e i)) afterMap).trans
      (Equiv.Perm.viaEmbedding_apply _ _ _)
  have part : ∀ x, p₁ x = x ∨ p₁ x = p x := by
    intro x
    by_cases inside : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := inside
      exact Or.inr ((afterApply i).trans (pairs i).symm)
    · exact Or.inl ((congrArg (fun P : Equiv.Perm (Fin M.dartCount) => P x) afterMap).trans
        (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ inside))
  have inv : p * p = 1 := Equiv.ext fun x => plane.1.2.1 x
  have inv₁ : p₁ * p₁ = 1 := by
    change p₁ = (swapFoldFrom 1 fullSpokePacket).viaEmbedding e at afterMap
    rw [afterMap, ← Equiv.Perm.viaEmbeddingHom_apply, ← map_mul,
      show swapFoldFrom 1 fullSpokePacket * swapFoldFrom 1 fullSpokePacket = 1 by decide, map_one]
  have newPair : p₁ (e 3) = e 7 := (afterApply 3).trans (congrArg e (by decide))
  have moved : p₁ (e 3) ≠ e 3 := newPair.trans_ne (e.injective.ne (by decide))
  have removed : removeInvolutionPair p₁ (e 3) = p₀ := by
    rw [removeInvolutionPair_eq_swap_mul inv₁, newPair, hp₁, ← mul_assoc]
    exact congrArg (· * p₀) (Equiv.swap_mul_self (e 3) (e 7)) |>.trans (one_mul p₀)
  have fullEuler := eulerOrbitEquality_of_partialPairing r p p₁ inv part (plane_map_euler M plane)
  have reducedEuler := eulerOrbitEquality_removeInvolutionPair r p₁ inv₁ (e 3) moved fullEuler
  dsimp only at reducedEuler
  rw [removed] at reducedEuler
  have edges := removeInvolutionPair_support_half_add_one inv₁ moved
  rw [removed] at edges
  let sys := eulerComponentSystem r p₀
  have cr (i j : Fin 8) (hs : alternatingRotation.SameCycle i j) : r.SameCycle (e i) (e j) :=
    (ret.sameCycle_iff r alternatingRotation e e.injective i j).mpr hs
  have bd : sys.Connected (e 3) (e 1) := sys.connected_of_left_sameCycle (cr 3 1 ⟨2, by decide⟩)
  have bB : sys.Connected (e 1) (e 6) := by
    have eq : sys.right (e 1) = e 6 := (beforeApply 1).trans (congrArg e (by decide))
    exact eq ▸ sys.connected_right_apply (e 1)
  have BD : sys.Connected (e 6) (e 7) := sys.connected_of_left_sameCycle (cr 6 7 ⟨1, by decide⟩)
  have conn : sys.Connected (e 3) (e 7) :=
    Relation.EqvGen.trans _ _ _ bd (Relation.EqvGen.trans _ _ _ bB BD)
  have switched : sys.swapRight (e 3) (e 7) = eulerComponentSystem r p₁ := by
    apply PermutationSystem.ext
    · rfl
    · exact hp₁.symm
  have conn' : (sys.swapRight (e 3) (e 7)).Connected (e 3) (e 7) := by
    rw [switched]
    exact newPair ▸ (eulerComponentSystem r p₁).connected_right_apply (e 3)
  have components := sys.componentCount_swapRight_eq_of_connected conn conn'
  rw [switched] at components
  have balance (packet : List (Fin 8 × Fin 8)) :
      orbitCount (r * swapFoldFrom 1 (packet.map fun pair => (e pair.1, e pair.2))) +
        orbitCount alternatingRotation = orbitCount r + orbitCount (swapFoldFrom alternatingRotation packet) := by
    have eq := orbitCount_embeddedSwapFold_balance_of_firstReturn r alternatingRotation e e.injective ret packet
    conv at eq => lhs; arg 1; arg 1; rw [← one_mul r, swapFoldFrom_mul_right]
    exact (congrArg (· + orbitCount alternatingRotation) (orbitCount_mul_comm r _)).trans eq
  have faces : orbitCount (r * p₁) + 1 = orbitCount (r * p₀) := by
    have low := balance fullSpokePacket
    have high := balance spokePacket
    change orbitCount (r * p₁) + orbitCount alternatingRotation = _ at low
    change orbitCount (r * p₀) + orbitCount alternatingRotation = _ at high
    have smaller := compact_orbit_change
    omega
  change (eulerComponentSystem r p₁).componentCount = (eulerComponentSystem r p₀).componentCount at components
  omega

/-- Four darts in cyclic order on one vertex cannot be paired alternately
to two distinct other vertices of a plane rotation map. -/
theorem no_alternating_spokes (M : MapCode) (plane : M.IsPlanar) {rows : List (List (Fin M.dartCount))}
    (valid : VertexRows M.rotation rows) {outer rowA rowB : List (Fin M.dartCount)}
    (outerMem : outer ∈ rows) (rowAMem : rowA ∈ rows) (rowBMem : rowB ∈ rows)
    (outerA : outer ≠ rowA) (outerB : outer ≠ rowB) (distinct : rowA ≠ rowB)
    {a b c d : Fin M.dartCount} (ordered : [a,b,c,d].Sublist outer)
    (aA : M.pairing a ∈ rowA) (bB : M.pairing b ∈ rowB)
    (cA : M.pairing c ∈ rowA) (dB : M.pairing d ∈ rowB) : False := by
  let p := M.pairingPermutation plane.1
  let r := M.rotationPermutation plane.1
  let spokes : List (Fin M.dartCount) := [a,b,c,d]
  let fromA : List (Fin M.dartCount) := [M.pairing a,M.pairing c]
  let fromB : List (Fin M.dartCount) := [M.pairing b,M.pairing d]
  have ha : a ∈ outer := ordered.subset (by simp)
  have hb : b ∈ outer := ordered.subset (by simp)
  have hc : c ∈ outer := ordered.subset (by simp)
  have hd : d ∈ outer := ordered.subset (by simp)
  have fromAMem : fromA ⊆ rowA := by simp [fromA, List.cons_subset, aA, cA]
  have fromBMem : fromB ⊆ rowB := by simp [fromB, List.cons_subset, bB, dB]
  have disjOA := (List.nodup_flatten.mp valid.nodup).2.forall outerMem rowAMem outerA
  have disjOB := (List.nodup_flatten.mp valid.nodup).2.forall outerMem rowBMem outerB
  have disjAB := (List.nodup_flatten.mp valid.nodup).2.forall rowAMem rowBMem distinct
  have ns : spokes.Nodup := ordered.nodup ((List.nodup_flatten.mp valid.nodup).1 _ outerMem)
  have a_c : a ≠ c := (List.nodup_cons.mp ns).1 ∘ (fun eq => by simp [eq])
  have b_d : b ≠ d := (List.nodup_cons.mp (List.nodup_cons.mp ns).2).1 ∘ (fun eq => by simp [eq])
  have pa_pc : M.pairing a ≠ M.pairing c := p.injective.ne a_c
  have pb_pd : M.pairing b ≠ M.pairing d := p.injective.ne b_d
  have nodup : (spokes ++ (fromA ++ fromB)).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨ns, ⟨by simp [fromA, pa_pc], by simp [fromB, pb_pd], ?_⟩, ?_⟩
    · exact fun _ hx _ hy => List.disjoint_iff_ne.mp disjAB _ (fromAMem hx) _ (fromBMem hy)
    · intro x hx y hy
      rcases List.mem_append.mp hy with inA | inB
      · exact List.disjoint_iff_ne.mp disjOA x (ordered.subset hx) y (fromAMem inA)
      · exact List.disjoint_iff_ne.mp disjOB x (ordered.subset hx) y (fromBMem inB)
  let slot : Fin 8 → Fin M.dartCount := ![a,b,c,d,M.pairing a,M.pairing c,M.pairing b,M.pairing d]
  let e : Fin 8 ↪ Fin M.dartCount := ⟨slot, List.nodup_ofFn.mp (show (List.ofFn slot).Nodup from nodup)⟩
  have hrot : VertexRows r rows := valid
  refine alternatingReturn_contradiction M plane e (firstReturnOnEmbedding_of_rows hrot
    alternatingRotation_vertexRows e ?_) ?_
  · intro row hrow
    simp only [alternatingRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl
    · refine ⟨outer, outerMem, ?_, firstReturnOnMarked_sublist r
        ((List.nodup_flatten.mp valid.nodup).1 _ outerMem) ordered (firstReturn_vertexRow hrot outerMem)⟩
      have outside (x : Fin M.dartCount) (hx : x ∈ rowA ∨ x ∈ rowB) : x ∉ outer := by
        rcases hx with hx | hx
        · exact fun h => List.disjoint_left.mp disjOA h hx
        · exact fun h => List.disjoint_left.mp disjOB h hx
      intro i
      change slot i ∈ outer ↔ _
      fin_cases i <;> simp [slot, ha, hb, hc, hd, outside _ (Or.inl aA), outside _ (Or.inl cA),
        outside _ (Or.inr bB), outside _ (Or.inr dB)]
    · refine ⟨rowA, rowAMem, ?_, firstReturn_vertexRow_pair hrot rowAMem aA cA pa_pc⟩
      have outside (x : Fin M.dartCount) (hx : x ∈ outer ∨ x ∈ rowB) : x ∉ rowA := by
        rcases hx with hx | hx
        · exact List.disjoint_left.mp disjOA hx
        · exact fun h => List.disjoint_left.mp disjAB h hx
      intro i
      change slot i ∈ rowA ↔ _
      fin_cases i <;> simp [slot, aA, cA, outside _ (Or.inl ha), outside _ (Or.inl hb),
        outside _ (Or.inl hc), outside _ (Or.inl hd), outside _ (Or.inr bB), outside _ (Or.inr dB)]
    · refine ⟨rowB, rowBMem, ?_, firstReturn_vertexRow_pair hrot rowBMem bB dB pb_pd⟩
      have outside (x : Fin M.dartCount) (hx : x ∈ outer ∨ x ∈ rowA) : x ∉ rowB := by
        rcases hx with hx | hx
        · exact List.disjoint_left.mp disjOB hx
        · exact List.disjoint_left.mp disjAB hx
      intro i
      change slot i ∈ rowB ↔ _
      fin_cases i <;> simp [slot, bB, dB, outside _ (Or.inl ha), outside _ (Or.inl hb),
        outside _ (Or.inl hc), outside _ (Or.inl hd), outside _ (Or.inr aA), outside _ (Or.inr cA)]
  · intro i
    fin_cases i <;> first | rfl | exact plane.1.2.1 _

/-- Labelling each boundary dart by the vertex at the opposite end of its
edge gives a noncrossing partition of the boundary. -/
theorem noncrossing_of_boundary_partition {β : Type} (M : MapCode) (plane : M.IsPlanar)
    {rows : List (List (Fin M.dartCount))} (valid : VertexRows M.rotation rows)
    {outer : List (Fin M.dartCount)} (outerMem : outer ∈ rows)
    (label : Fin M.dartCount → β) (vertex : β → List (Fin M.dartCount))
    (mateRow : ∀ x ∈ outer, vertex (label x) ∈ rows ∧ vertex (label x) ≠ outer ∧
      M.pairing x ∈ vertex (label x)) (injective : Set.InjOn vertex (label '' {x | x ∈ outer})) :
    NoncrossingLabels (outer.map label) := by
  intro A B distinct alternating
  obtain ⟨positions, sub, eq⟩ := List.sublist_map_iff.mp alternating
  have length : positions.length = 4 := (List.length_map label).symm.trans (congrArg List.length eq).symm
  rcases positions with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, more⟩⟩⟩⟩⟩ <;> simp at length
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  obtain ⟨aA, bB, cA, dB⟩ := eq
  have aMem : a ∈ outer := sub.subset (by simp)
  have bMem : b ∈ outer := sub.subset (by simp)
  have cMem : c ∈ outer := sub.subset (by simp)
  have dMem : d ∈ outer := sub.subset (by simp)
  have separate : vertex A ≠ vertex B := fun eq => distinct (injective ⟨a, aMem, aA.symm⟩ ⟨b, bMem, bB.symm⟩ eq)
  have ha := mateRow a aMem
  have hb := mateRow b bMem
  have hc := mateRow c cMem
  have hd := mateRow d dMem
  rw [← aA] at ha
  rw [← bB] at hb
  rw [← cA] at hc
  rw [← dB] at hd
  exact no_alternating_spokes M plane valid outerMem ha.1 hb.1 ha.2.1.symm hb.2.1.symm
    separate sub ha.2.2 hb.2.2 hc.2.2 hd.2.2

end Undec.SingleConstraint
