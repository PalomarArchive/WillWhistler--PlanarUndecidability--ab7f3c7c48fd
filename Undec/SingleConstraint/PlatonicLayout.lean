module

public import Undec.SingleConstraint.PlatonicVanishing
public import Undec.Network.SelectorRotation
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Finite certificates for alternating-tile incidence codes. -/

@[expose] public section

namespace Undec.SingleConstraint

open Core.Holant.Source
open scoped BigOperators

/-- The ports at all constraints, the variables carrying even ports,
and the variables carrying odd ports. -/
structure PlatonicLayout (e : ℕ) where
  constraints : List (List (Fin e))
  evenVariables : List (List (Fin e))
  oddVariables : List (List (Fin e))

namespace PlatonicLayout

variable {e : ℕ} (L : PlatonicLayout e)

abbrev code : Code :=
  ⟨e, L.constraints.map (⟨0, ·⟩), (L.evenVariables ++ L.oddVariables).map (⟨0, ·⟩), []⟩

/-- Each edge occurs at one constraint and one variable, and its parity
gives its kind at both ends. -/
def HasIncidences (m uDegree sDegree : ℕ) : Prop :=
  (∀ row ∈ L.constraints, row.length = 2 * m ∧
    ∀ i : Fin row.length, (row.get i).val % 2 = i.val % 2) ∧
  (∀ row ∈ L.evenVariables, row.length = uDegree ∧ row ≠ [] ∧ ∀ d ∈ row, d.val % 2 = 0) ∧
  (∀ row ∈ L.oddVariables, row.length = sDegree ∧ row ≠ [] ∧ ∀ d ∈ row, d.val % 2 ≠ 0) ∧
  (∀ d : Fin e, L.constraints.flatten.count d = 1 ∧
    (L.evenVariables ++ L.oddVariables).flatten.count d = 1)

instance (m uDegree sDegree : ℕ) : Decidable (L.HasIncidences m uDegree sDegree) := by
  unfold HasIncidences
  infer_instance

theorem wellFormed {m uDegree sDegree : ℕ} (ω : Qbar)
    (cert : L.HasIncidences m uDegree sDegree) : L.code.WellFormed (cspPalette (alternatingTile ω m)) := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · intro row mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.zero_lt_one, (cert.1 r hr).1⟩
  · intro row mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    refine Or.inr ⟨rfl, rfl, ?_⟩
    rcases List.mem_append.mp hr with hu | hs
    · exact (cert.2.1 r hu).2.1
    · exact (cert.2.2.1 r hs).2.1
  · have flat (rows : List (List (Fin e))) : sidePorts (rows.map (⟨0, ·⟩)) = rows.flatten := by
      rw [List.flatten_eq_flatMap, sidePorts, List.flatMap_map]
      rfl
    change List.count d (sidePorts (L.constraints.map (⟨0, ·⟩))) + List.count (d, false) [] = 1 ∧
      List.count d (sidePorts ((L.evenVariables ++ L.oddVariables).map (⟨0, ·⟩))) + List.count (d, true) [] = 1 ∧
        List.count (d, false) [] + List.count (d, true) [] ≤ 1
    simpa only [flat, List.count_nil, Nat.add_zero, Nat.zero_le, and_true] using cert.2.2.2 d

open scoped Classical in
theorem value {m uDegree sDegree : ℕ} {ω : Qbar} (cert : L.HasIncidences m uDegree sDegree) :
    holant (cspPalette (alternatingTile ω m)) L.code =
      mixedMoment ω uDegree 0 ^ L.evenVariables.length * mixedMoment ω 0 sDegree ^ L.oddVariables.length := by
  let h : TileIncidences ω m L.code := ⟨rfl, L.wellFormed ω cert⟩
  have parity (d : Fin e) : h.evenLeg d ↔ d.val % 2 = 0 := by
    obtain ⟨r, i, hi⟩ := h.exists_leftPort d
    obtain ⟨row, hrow, same⟩ := List.mem_map.mp (List.get_mem L.code.left r)
    have slots (s : Row e) (eq : ⟨0, row⟩ = s) (j : Fin s.ports.length) :
        (s.ports.get j).val % 2 = j.val % 2 := by
      subst s
      exact (cert.1 row hrow).2 j
    rw [← hi, h.evenLeg_leftPort, slots _ same]
  have moment (r : Fin L.code.right.length) :
      mixedMoment ω (h.uCount r) (h.sCount r) =
        if r.val < L.evenVariables.length then mixedMoment ω uDegree 0 else mixedMoment ω 0 sDegree := by
    by_cases hr : r.val < L.evenVariables.length
    · have row : (L.code.right.get r).ports = L.evenVariables.get ⟨r.val, hr⟩ := by
        change ((L.evenVariables ++ L.oddVariables).map (fun x => (⟨0, x⟩ : Row e)))[r.val].ports =
          L.evenVariables.get ⟨r.val, hr⟩
        rw [List.getElem_map, List.getElem_append_left hr]
        rfl
      obtain ⟨len, _, even⟩ := cert.2.1 _ (List.get_mem _ _)
      obtain ⟨hu, hs⟩ := h.counts_even_ports r (fun d hd => (parity d).mpr (even d (row ▸ hd)))
      rw [hu, hs, (congrArg List.length row).trans len, ite_eq_left hr]
    · have index : r.val - L.evenVariables.length < L.oddVariables.length := by
        have bound := r.isLt
        simp only [code, List.length_map, List.length_append] at bound
        omega
      have row : (L.code.right.get r).ports =
          L.oddVariables.get ⟨r.val - L.evenVariables.length, index⟩ := by
        change ((L.evenVariables ++ L.oddVariables).map (fun x => (⟨0, x⟩ : Row e)))[r.val].ports =
          L.oddVariables.get ⟨r.val - L.evenVariables.length, index⟩
        rw [List.getElem_map, List.getElem_append_right (Nat.le_of_not_lt hr)]
        rfl
      obtain ⟨len, _, odd⟩ := cert.2.2.1 _ (List.get_mem _ _)
      obtain ⟨hu, hs⟩ := h.counts_odd_ports r (fun d hd => (parity d).not.mpr (odd d (row ▸ hd)))
      rw [hu, hs, (congrArg List.length row).trans len, ite_eq_right hr]
  rw [h.value_eq_mixedMoments]
  simp_rw [moment]
  let count : L.code.right.length = L.evenVariables.length + L.oddVariables.length :=
    (List.length_map ..).trans List.length_append
  rw [← Equiv.prod_comp (finCongr count).symm, Fin.prod_univ_add]
  simp [Fin.is_lt, show ∀ i : Fin L.oddVariables.length, ¬ (L.evenVariables.length + i.val < L.evenVariables.length)
    from fun i => Nat.not_lt.mpr (Nat.le_add_right _ _)]

/-- A compact lookup table for a finite function. -/
def lookup {n : ℕ} (pos : 0 < n) (entries : Array ℕ) (i : Fin n) : Fin n :=
  ⟨(entries[i.val]?.getD 0) % n, Nat.mod_lt _ pos⟩

abbrev candidateMap (pos : 0 < e * 2) (rotation : Array ℕ) : MapCode :=
  ⟨e * 2, lookup pos rotation, (Core.Holant.Bridge.toMapCode L.code.toHolant (Equiv.refl _)).pairing⟩

/-- The rotation table follows every displayed cyclic row on each side. -/
def FollowsRows (L : PlatonicLayout e) (rot : Fin (e * 2) → Fin (e * 2)) : Prop :=
  (∀ row ∈ L.constraints, ∀ i : Fin row.length,
    rot (L.code.dartNumber (row.get i, false)) =
      L.code.dartNumber (cyclicNext row i, false)) ∧
  (∀ row ∈ L.evenVariables ++ L.oddVariables, ∀ i : Fin row.length,
    rot (L.code.dartNumber (row.get i, true)) =
      L.code.dartNumber (cyclicNext row i, true))

instance (rot : Fin (e * 2) → Fin (e * 2)) : Decidable (L.FollowsRows rot) := by
  unfold FollowsRows
  infer_instance

private theorem candidateMap_eq {ω : Qbar} {m : ℕ} (well : L.code.WellFormed (cspPalette (alternatingTile ω m)))
    (pos : 0 < e * 2) (rotation : Array ℕ)
    (follows : L.FollowsRows (L.candidateMap pos rotation).rotation) :
    L.candidateMap pos rotation = L.code.toMapCode well := by
  let c := L.code
  let M := L.candidateMap pos rotation
  have atPort (side : Bool) (rows : List (Row e))
      (steps : ∀ row ∈ rows, ∀ i : Fin row.ports.length,
        M.rotation (c.dartNumber (row.ports.get i, side)) = c.dartNumber (cyclicNext row.ports i, side))
      (canon : ∀ row ∈ rows, ∀ i : Fin row.ports.length,
        c.canonicalRotation well (row.ports.get i, side) = (cyclicNext row.ports i, side))
      (d : Fin e) (occurs : d ∈ sidePorts rows) :
      M.rotation (c.dartNumber (d, side)) = (c.toMapCode well).rotation (c.dartNumber (d, side)) := by
    obtain ⟨row, hr, hd⟩ := List.mem_flatMap.mp occurs
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    rw [steps _ hr i, c.toMapCode_rotation, canon _ hr i]
  apply Undec.Network.mapCode_eq_of_tables _ rfl
  funext d
  obtain ⟨⟨edge, side⟩, rfl⟩ := c.dartNumber.surjective d
  have matching := c.canonicalRotation_matches well
  cases side
  · refine atPort false c.left ?_ matching.1 edge ?_
    · intro row mem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
      exact follows.1 r hr
    · have one : (sidePorts c.left).count edge = 1 := by
        simpa only [code, List.count_nil, Nat.add_zero] using (well.2.2 edge).1
      exact List.count_pos_iff.mp (one.symm ▸ Nat.zero_lt_one)
  · refine atPort true c.right ?_ matching.2.1 edge ?_
    · intro row mem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
      exact follows.2 r hr
    · have one : (sidePorts c.right).count edge = 1 := by
        simpa only [code, List.count_nil, Nat.add_zero] using (well.2.2 edge).2.1
      exact List.count_pos_iff.mp (one.symm ▸ Nat.zero_lt_one)

/-- Count candidate face representatives by testing the four entries of
each orbit. -/
def quadrangleFaceCount (M : MapCode) : ℕ :=
  ((List.finRange M.dartCount).filter
    (fun d => decide (∀ j : Fin 4, d.val ≤ (M.faceRotation^[j.val] d).val))).length

private theorem faceCount_eq_quadrangles (M : MapCode) (large : 4 ≤ M.dartCount)
    (quadrangle : ∀ d, M.faceRotation^[4] d = d) : M.faceCount = quadrangleFaceCount M := by
  let localMin (d : Fin M.dartCount) := ∀ j : Fin 4, d.val ≤ (M.faceRotation^[j.val] d).val
  have same (d) : MapCode.isOrbitMin M.faceRotation d = true ↔ localMin d := by
    rw [MapCode.isOrbitMin_iff]
    constructor
    · intro h j
      by_cases zero : j.val = 0
      · simp [zero]
      · exact h j.val (by omega) (by have := j.isLt; omega)
    · intro h j _ _
      have period : Function.IsPeriodicPt M.faceRotation 4 d := quadrangle d
      exact (period.iterate_mod_apply j) ▸ h ⟨j % 4, Nat.mod_lt j (by decide)⟩
  let darts := List.finRange M.dartCount
  let test (d : Fin M.dartCount) := decide (localMin d)
  have length : (darts.filter test).toFinset.card = (darts.filter test).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter test)
  have allDarts : darts.toFinset = Finset.univ := by ext d; simp [darts]
  rw [quadrangleFaceCount, ← length, List.toFinset_filter, allDarts, MapCode.faceCount, MapCode.countOrbits]
  congr 1
  ext d
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, test, decide_eq_true_eq] using same d

private theorem rooted_connected (M : MapCode) (well : M.WellFormed) (parent : Fin M.dartCount → Fin M.dartCount)
    (root : Fin M.dartCount) (depth : ℕ) (towards : ∀ d, parent d = d ∨ M.ComponentStep (parent d) d)
    (reaches : ∀ d, parent^[depth] d = root) : M.Connected := by
  have ancestor (k : ℕ) (d : Fin M.dartCount) : Relation.EqvGen M.ComponentStep (parent^[k] d) d := by
    induction k generalizing d with
    | zero => exact .refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      refine .trans _ _ _ (ih (parent d)) ?_
      rcases towards d with self | step
      · rw [self]
        exact .refl _
      · exact .rel _ _ step
  have fromRoot (d : Fin M.dartCount) : Relation.EqvGen M.ComponentStep root d :=
    reaches d ▸ ancestor depth d
  intro d d'
  exact (M.mem_reachableFrom_iff_eqvGen well _ _).mpr
    (.trans _ _ _ (.symm _ _ (fromRoot d)) (fromRoot d'))

/-- A rooted spanning tree and four-step face cycles suffice to check the
Euler equation for this closed example. -/
theorem plane_of_certificate {ω : Qbar} {m uDegree sDegree : ℕ}
    (inc : L.HasIncidences m uDegree sDegree)
    (pos : 0 < e * 2) (rotation parents : Array ℕ) (depth : ℕ)
    (follows : L.FollowsRows (lookup pos rotation))
    (large : 4 ≤ e * 2)
    (quadrangle : let M := L.candidateMap pos rotation; ∀ d, M.faceRotation^[4] d = d)
    (towards : let M := L.candidateMap pos rotation; let p := lookup pos parents
      ∀ d, (p d).val = d.val ∨ (M.rotation (p d)).val = d.val ∨ (M.pairing (p d)).val = d.val)
    (reaches : ∀ d, (lookup pos parents)^[depth] d = ⟨0, pos⟩)
    (euler : L.code.vertexCount + quadrangleFaceCount (L.candidateMap pos rotation) = e + 2) :
    L.code.IsPlane := by
  let valid := L.wellFormed ω inc
  let M := L.candidateMap pos rotation
  have maps : M = L.code.toMapCode valid := L.candidateMap_eq valid pos rotation follows
  have well : M.WellFormed := maps.symm ▸ L.code.toMapCode_wellFormed valid
  have steps (d : Fin (e * 2)) :
      lookup pos parents d = d ∨ M.ComponentStep (lookup pos parents d) d :=
    (towards d).imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
  have count := M.componentCount_eq_one_of_connected
    (rooted_connected M well (lookup pos parents) ⟨0, pos⟩ depth steps reaches) pos
  have vertices : M.vertexCount = L.code.vertexCount :=
    (congrArg MapCode.vertexCount maps).trans (L.code.toMapCode_vertexCount valid)
  have edges : M.edgeCount = e :=
    (congrArg MapCode.edgeCount maps).trans (L.code.toMapCode_edgeCount valid)
  have eulerZ : (L.code.vertexCount : ℤ) + (quadrangleFaceCount M : ℤ) = (e : ℤ) + 2 := by
    exact_mod_cast euler
  have plane : M.IsPlanar := by
    refine ⟨well, ?_⟩
    change M.eulerCharacteristic = 2 * (M.componentCount : ℤ) - 2 * (0 : ℤ)
    rw [MapCode.eulerCharacteristic, vertices, faceCount_eq_quadrangles M large quadrangle, edges, count]
    omega
  exact (L.code.isPlane_iff_toMapCode valid).mpr (maps ▸ plane)

end PlatonicLayout

end Undec.SingleConstraint
