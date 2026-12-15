module

public import Undec.Medial.CableGeometry
public import Undec.Network.CapAttachment

/-! Exact value transport from logical edges to the two-state physical cables. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

open scoped BigOperators

private def rowPort {n : ℕ} (side : Bool) (ports : List (Fin n))
    (index : Fin (ports.length * 2)) : Fin (n * 2) :=
  let p := finProdFinEquiv.symm index
  port side (ports.get p.1) p.2

private theorem cablePorts_ofFn {n : ℕ} (side : Bool) (ports : List (Fin n)) :
    cablePorts side ports = List.ofFn (rowPort side ports) := by
  rw [List.ofFn_mul]
  have hindex (i : Fin ports.length) (j : Fin 2) (hj : i.val * 2 + j.val < ports.length * 2) :
      rowPort side ports ⟨i.val * 2 + j.val, hj⟩ = port side (ports.get i) j := by
    have hi : (⟨i.val * 2 + j.val, hj⟩ : Fin (ports.length * 2)) = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [Nat.add_comm, Nat.mul_comm]
    rw [hi]
    simp [rowPort]
  simp_rw [hindex]
  have htuple (edge : Fin n) :
      (List.ofFn fun j : Fin 2 => port side edge j) = [port side edge 0, port side edge 1] := by
    simp [List.ofFn_succ]
  simp_rw [htuple]
  change (ports.map (fun edge => [port side edge 0, port side edge 1])).flatten = _
  exact congrArg List.flatten (List.ofFn_getElem_eq_map ports (fun edge => [port side edge 0, port side edge 1])).symm

private theorem cablePorts_get {n : ℕ} (side : Bool) (ports : List (Fin n))
    (h : (cablePorts side ports).length = ports.length * 2) (i : Fin ports.length) (j : Fin 2) :
    (cablePorts side ports).get ((port side i j).cast h.symm) = port false (ports.get i) j := by
  have hlist := congrArg (fun l : List (Fin (n * 2)) => l[(port side i j).val]?)
    (cablePorts_ofFn side ports)
  have hleft : (port side i j).val < (cablePorts side ports).length := h.symm ▸ (port side i j).isLt
  have hright : (port side i j).val < (List.ofFn (rowPort side ports)).length := by
    simp
  rw [List.getElem?_eq_getElem hleft, List.getElem?_eq_getElem hright, List.getElem_ofFn] at hlist
  have he := Option.some.inj hlist
  refine he.trans ?_
  change rowPort side ports (port side i j) = _
  cases side <;> simp only [rowPort, port, Bool.false_eq_true, ite_false, ite_true,
    Equiv.symm_apply_apply, Fin.rev_rev]

private def rowExpanded {n : ℕ} (side : Bool) (r : Undec.Row n) : Undec.Row (n * 2) :=
   ⟨r.label, cablePorts side r.ports⟩

private theorem rowValue_cable {K : Type} [CommSemiring K]
    (c : Undec.Code) (side : Bool) (sigs : List (Undec.Signature K 2))
    (r : Undec.Row c.edgeCount) (h : r.Valid sigs) (a : Fin (c.edgeCount * 2) → Fin 2) :
    Undec.rowValue (sigs.map (physicalTensor side)) a (rowExpanded side r) =
      if ∀ edge ∈ r.ports, a (port false edge 1) = (a (port false edge 0)).rev then
        Undec.rowValue sigs (decode false a) r else 0 := by
  obtain ⟨hi, harity⟩ := h
  let i : Fin sigs.length := ⟨r.label, hi⟩
  let j : Fin (sigs.map (physicalTensor side)).length := i.cast (List.length_map _).symm
  let S := sigs.get i
  have hj : (sigs.map (physicalTensor side)).get j = physicalTensor side S := List.getElem_map _
  let hlen := (cablePorts_length side r.ports).trans (congrArg (· * 2) harity)
  let input (t : Fin (S.arity * 2)) := a ((rowExpanded side r).ports.get (t.cast hlen.symm))
  let output (k : Fin S.arity) := decode false a (r.ports.get (k.cast harity.symm))
  have hvalue : Undec.rowValue sigs (decode false a) r = S.table output :=
    Undec.Code.rowValue_of_signature c sigs r _ i rfl rfl harity
  have hin (k : Fin S.arity) (s : Fin 2) :
      input (port side k s) = a (port false (r.ports.get (k.cast harity.symm)) s) := by
    have hp : ((port side k s).cast (congrArg (· * 2) harity).symm) =
        port side (k.cast harity.symm) s := Fin.ext rfl
    exact congrArg a ((congrArg ((rowExpanded side r).ports.get) (congrArg (Fin.cast
      (cablePorts_length side r.ports).symm) hp)).trans
        (cablePorts_get side r.ports (cablePorts_length side r.ports) (k.cast harity.symm) s))
  have hdecode : decode side input = output := funext fun k => hin k 0
  have hrow : IsCabled input ↔ ∀ edge ∈ r.ports, a (port false edge 1) = (a (port false edge 0)).rev := by
    constructor
    · intro hh edge he
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
      have hk := hh.opposite side (k.cast harity)
      rw [hin, hin] at hk
      exact hk
    · intro hh k
      have hk := hh (r.ports.get (k.cast harity.symm)) (List.get_mem _ _)
      cases side
      · rw [← hin k 1, ← hin k 0] at hk
        exact hk
      · have he := ((Fin.rev_rev _).symm).trans ((congrArg Fin.rev hk).symm)
        change a (port false (r.ports.get (k.cast harity.symm)) 0) =
          (a (port false (r.ports.get (k.cast harity.symm)) 1)).rev at he
        rw [← hin k 0, ← hin k 1] at he
        exact he
  calc
    _ = (physicalTensor side S).table input :=
      Undec.Code.rowValue_of_signature (cableCode c) _ _ a j rfl hj hlen
    _ = _ := by
      change (if IsCabled input then S.table (decode side input) else 0) = _
      simp only [hrow, hdecode, hvalue]

private theorem cable_weight {K : Type} [CommSemiring K] (c : Undec.Code) (p : Undec.Palette K 2)
    (h : c.WellFormed p) (finite : p.equalities = false) (closed : c.legs = [])
    (a : Fin (c.edgeCount * 2) → Fin 2) :
    (cableCode c).weight (cablePalette p) a =
      if IsCabled a then c.weight p (decode false a) else 0 := by
  classical
  let f (r : Undec.Row c.edgeCount) := Undec.rowValue ((cablePalette p).left) a (rowExpanded false r)
  let g (r : Undec.Row c.edgeCount) := Undec.rowValue ((cablePalette p).right) a (rowExpanded true r)
  have hw : (cableCode c).weight (cablePalette p) a = (c.left.map f).prod * (c.right.map g).prod := by
    have hs : Undec.structuralValue (cablePalette p) a = Undec.rowValue (cablePalette p).right a := by
      funext r
      simp [Undec.structuralValue, cablePalette]
    simp [Undec.Code.weight, cableCode, hs, List.map_map, Function.comp_def, rowExpanded, f, g]
  rw [hw]
  by_cases ha : IsCabled a
  · rw [ite_eq_left ha]
    have hleft (r : Undec.Row c.edgeCount) (hr : r ∈ c.left) :
        f r = Undec.rowValue p.left (decode false a) r :=
      (rowValue_cable c false p.left r (h.1 r hr) a).trans (ite_eq_left fun e _ => ha e)
    have hright (r : Undec.Row c.edgeCount) (hr : r ∈ c.right) :
        g r = Undec.structuralValue p (decode false a) r := by
      have hv := (h.2.1 r hr).resolve_right (by simp [finite])
      exact (rowValue_cable c true p.right r hv a).trans
        ((ite_eq_left fun e _ => ha e).trans (by simp [Undec.structuralValue, finite]))
    exact congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left hleft))
      (congrArg List.prod (List.map_congr_left hright))
  · rw [ite_eq_right ha]
    obtain ⟨edge, he⟩ := not_forall.mp ha
    have hcount : (Undec.sidePorts c.left).count edge = 1 := by
      simpa [closed] using (h.2.2 edge).1
    have hm : edge ∈ Undec.sidePorts c.left := List.count_pos_iff.mp (by rw [hcount]; decide)
    obtain ⟨r, hr, her⟩ := List.mem_flatMap.mp hm
    have hv : f r = 0 := (rowValue_cable c false p.left r (h.1 r hr) a).trans
      (ite_eq_right fun hh => he (hh edge her))
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, hv⟩), zero_mul]

/-- The closed cable network has exactly the value of the logical network on two states. -/
theorem cableCode_holant {K : Type} [CommSemiring K] (c : Undec.Code) (p : Undec.Palette K 2)
    (h : c.WellFormed p) (finite : p.equalities = false) (closed : c.legs = []) :
    Undec.holant (cablePalette p) (cableCode c) = Undec.holant p c := by
  unfold Undec.holant
  calc
    _ = ∑ a : Fin (c.edgeCount * 2) → Fin 2, if IsCabled a then c.weight p (decode false a) else 0 :=
      Finset.sum_congr rfl (fun a _ => cable_weight c p h finite closed a)
    _ = _ := sum_decode false (c.weight p)

end Undec.Medial.RestrictedCables
