module

public import Undec.Network.TileEvaluation
public import Undec.Network.Rotation
public import Undec.SingleConstraint.WeightedFaces

/-! Corner weights for incidences supported by the five-cycle differences. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source (MapCode)
open scoped BigOperators

private abbrev leftPortEdge {c : Code} (x : c.LeftPort) : Fin c.edgeCount :=
  (c.left.get x.1).ports.get x.2

private theorem leftPortEdge_injective {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) : Function.Injective (leftPortEdge (c := c)) := by
  have embeddedRow (r : Fin c.left.length) :
      r.val < c.rotationRows.length := by simp [Code.rotationRows]; omega
  have atRow (r : Fin c.left.length) :
      c.rotationRows.get ⟨r.val, embeddedRow r⟩ = c.numberedRow false (c.left.get r) := by
    simp only [Code.rotationRows, List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem_append_left (by simpa only [List.length_map] using r.isLt), List.getElem_map]
  let position (x : c.LeftPort) : Undec.Core.Holant.Bridge.RowPort c.rotationRows :=
    ⟨⟨x.1.val, embeddedRow x.1⟩, x.2.cast (by rw [atRow]; simp [Code.numberedRow])⟩
  have numbered (x : c.LeftPort) :
      c.portNumberEquiv wf (position x) = c.dartNumber (leftPortEdge x, false) := by
    change ((c.rotationRows.get ⟨x.1.val, embeddedRow x.1⟩).ports.get _) = _
    have selected := atRow x.1
    simp only [List.get_eq_getElem] at selected
    simp only [List.get_eq_getElem, selected, Code.numberedRow, List.getElem_map, Fin.val_cast]
  rintro ⟨r, i⟩ ⟨s, j⟩ same
  have positions : position ⟨r, i⟩ = position ⟨s, j⟩ := (c.portNumberEquiv wf).injective (by
    rw [numbered, numbered, same])
  have rowEq : r = s :=
    Fin.ext (congrArg (fun x : Undec.Core.Holant.Bridge.RowPort c.rotationRows => x.1.val) positions)
  subst s
  have portEq : i = j :=
    Fin.ext (congrArg (fun x : Undec.Core.Holant.Bridge.RowPort c.rotationRows => x.2.val) positions)
  subst j
  rfl

private theorem port_on_side {c : Code} {e : Fin c.edgeCount} {side : Bool}
    {rows : List (Row c.edgeCount)}
    (count : (sidePorts rows).count e + c.legs.count (e, side) = 1)
    (internal : (e, side) ∉ c.legs) : ∃ row ∈ rows, e ∈ row.ports := by
  have occurs : e ∈ sidePorts rows := by
    apply List.count_pos_iff.mp
    rw [List.count_eq_zero_of_not_mem internal, add_zero] at count
    omega
  exact List.mem_flatMap.mp occurs

private theorem rotation_mem_boundary {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) {d : Dart c} (boundary : d ∈ c.legs) :
    c.canonicalRotation wf d ∈ c.legs := by
  have follows := (c.closedDartRows_vertexRows wf).follows _ List.mem_cons_self d
    (List.mem_reverse.mpr boundary)
  exact List.mem_reverse.mp (follows ▸ List.formPerm_apply_mem_of_mem (List.mem_reverse.mpr boundary))

private theorem card_leftPorts {c : Code} (arity : ℕ)
    (leftArity : ∀ row ∈ c.left, row.ports.length = arity) :
    Fintype.card c.LeftPort = arity * c.left.length := by
  have arities (r : Fin c.left.length) := leftArity _ (List.get_mem c.left r)
  simp only [Code.LeftPort, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [arities]
  simp [Nat.mul_comm]

/-- The interior face walks have positive weight divisible by five. Each
exceptional face accounts for a boundary dart, and the constraint corners
contribute twice the total number of constraint ports. -/
theorem five_mul_faceCount_le_of_open_cycle_support
    {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) (arity : ℕ) (multiple : 5 ∣ arity)
    (leftArity : ∀ row ∈ c.left, row.ports.length = arity)
    (a : Fin c.edgeCount → ZMod 5)
    (constant : ∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e')
    (support : ∀ row ∈ c.left, ∀ i : Fin row.ports.length,
      a (row.ports.get i) = (i.val : ZMod 5) ∨ a (row.ports.get i) = (i.val : ZMod 5) + 2) :
    5 * (c.toMapCode wf).faceCount ≤ 2 * (arity * c.left.length) + 5 * c.legs.length := by
  classical
  let next : Equiv.Perm c.LeftPort := Equiv.sigmaCongrRight (fun r => finRotate (c.left.get r).ports.length)
  let incoming : c.LeftPort ↪ Dart c :=
    ⟨fun x => (leftPortEdge x, true), fun _ _ h => leftPortEdge_injective wf (congrArg Prod.fst h)⟩
  let identify : c.LeftPort ≃ Set.range incoming := Equiv.ofInjective incoming incoming.injective
  let face : Equiv.Perm (Dart c) := (flipPerm c).trans (c.canonicalRotation wf)
  let boundary := c.legs.toFinset
  have faceNext (d : Dart c) : face.SameCycle d (face d) := ⟨1, by simp⟩
  have clean_pair (d : Dart c) (clean : ∀ b ∈ boundary, ¬ face.SameCycle d b) :
      flipPerm c d ∉ c.legs := by
    intro h
    exact clean (face d) (List.mem_toFinset.mpr (rotation_mem_boundary wf h)) (faceNext d)
  have choices (x : c.LeftPort) :
      ∃ t : ℕ, t ≤ 1 ∧ a (leftPortEdge x) = (x.2.val : ZMod 5) + 2 * (t : ZMod 5) := by
    rcases support _ (List.get_mem _ x.1) x.2 with h | h
    · exact ⟨0, by decide, by simpa only [Nat.cast_zero, mul_zero, add_zero] using h⟩
    · exact ⟨1, le_rfl, by simpa only [Nat.cast_one, mul_one] using h⟩
  choose ε εBound atIncidence using choices
  let corner (x : c.LeftPort) : ℕ := 2 + ε x - ε (next x)
  let weight (d : Dart c) : ℕ :=
    if h : d ∈ Set.range incoming then corner (identify.symm ⟨d, h⟩) else 0
  let label (d : Dart c) : ZMod 5 := 2 * a d.1
  have weightAt (x : c.LeftPort) : weight (incoming x) = corner x := by
    have inRange : incoming x ∈ Set.range incoming := ⟨x, rfl⟩
    unfold weight
    rw [dite_eq_left inRange]
    exact congrArg corner (identify.symm_apply_apply x)
  have step_left (x : c.LeftPort) : face (incoming x) = (leftPortEdge (next x), false) := by
    rcases x with ⟨r, i⟩
    let row := c.left.get r
    change c.canonicalRotation wf (row.ports.get i, false) =
      (row.ports.get (finRotate row.ports.length i), false)
    rw [(c.canonicalRotation_matches wf).1 row (List.get_mem c.left r) i]
    change (row.ports.get _, false) = _
    congr 2
    apply Fin.ext
    simp [finRotate_apply, Fin.add_def]
    rfl
  have step_index (x : c.LeftPort) :
      ((next x).2.val : ZMod 5) = (x.2.val : ZMod 5) + 1 := by
    rcases x with ⟨r, i⟩
    let row := c.left.get r
    change ((finRotate row.ports.length i).val : ZMod 5) = (i.val : ZMod 5) + 1
    have zero : (row.ports.length : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (leftArity row (List.get_mem c.left r) ▸ multiple)
    have step : (((i.val + 1) % row.ports.length : ℕ) : ZMod 5) = (i.val : ZMod 5) + 1 := by
      have split := congrArg (fun n : ℕ => (n : ZMod 5)) (Nat.mod_add_div (i.val + 1) row.ports.length)
      simpa [Nat.cast_add, Nat.cast_mul, zero] using split
    simpa [row, finRotate_apply, Fin.add_def] using step
  have step_right (e : Fin c.edgeCount) (internal : (e, true) ∉ c.legs) :
      (face (e, false)).2 = true ∧ a (face (e, false)).1 = a e := by
    obtain ⟨row, hrow, he⟩ := port_on_side (wf.2.2 e).2.1 internal
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    let j : Fin row.ports.length :=
      ⟨(i.val + 1) % row.ports.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have step : face (row.ports.get i, false) = (row.ports.get j, true) :=
      (c.canonicalRotation_matches wf).2.1 row hrow i
    rw [step]
    exact ⟨rfl, constant row hrow _ (List.get_mem _ _) _ (List.get_mem _ _)⟩
  have incoming_at (e : Fin c.edgeCount) (internal : (e, false) ∉ c.legs) :
      ∃ x : c.LeftPort, incoming x = (e, true) := by
    obtain ⟨row, hrow, he⟩ := port_on_side (wf.2.2 e).1 internal
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hrow
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact ⟨⟨r, i⟩, rfl⟩
  have difference (d : Dart c) (clean : ∀ b ∈ boundary, ¬ face.SameCycle d b) :
      (weight d : ZMod 5) = label (face d) - label d := by
    rcases d with ⟨e, side⟩
    cases side
    · have notIncoming : (e, false) ∉ Set.range incoming := by
        rintro ⟨x, hx⟩
        exact (by decide : true ≠ false) (congrArg Prod.snd hx)
      have zeroWeight : weight (e, false) = 0 := by
        unfold weight
        exact dite_eq_right notIncoming
      simp [zeroWeight, label, (step_right e (clean_pair _ clean)).2]
    · obtain ⟨x, hx⟩ := incoming_at e (clean_pair _ clean)
      rw [← hx, weightAt, step_left]
      have subtraction : ε (next x) ≤ 2 + ε x := (εBound _).trans (by omega)
      change ((2 + ε x - ε (next x) : ℕ) : ZMod 5) =
        2 * a (leftPortEdge (next x)) - 2 * a (leftPortEdge x)
      rw [Nat.cast_sub subtraction, Nat.cast_add, atIncidence (next x), atIncidence x, step_index]
      have modFive : (4 : ZMod 5) = -1 := by decide
      have arithmetic :
          2 * ((x.2.val : ZMod 5) + 1 + 2 * (ε (next x) : ZMod 5)) -
            2 * ((x.2.val : ZMod 5) + 2 * (ε x : ZMod 5)) =
            2 + 4 * ((ε (next x) : ZMod 5) - ε x) := by ring
      rw [arithmetic, modFive]
      push_cast
      ring
  have positiveIncoming (e : Fin c.edgeCount) (internal : (e, false) ∉ c.legs) :
      0 < weight (e, true) := by
    obtain ⟨x, hx⟩ := incoming_at e internal
    rw [← hx, weightAt]
    have bound := εBound (next x)
    change 0 < 2 + ε x - ε (next x)
    omega
  have positive (d : Dart c) (clean : ∀ b ∈ boundary, ¬ face.SameCycle d b) :
      ∃ d', face.SameCycle d d' ∧ 0 < weight d' := by
    rcases d with ⟨e, side⟩
    cases side
    · let d' := face (e, false)
      have same : face.SameCycle (e, false) d' := faceNext _
      have clean' : ∀ b ∈ boundary, ¬ face.SameCycle d' b :=
        fun b hb h => clean b hb (same.trans h)
      have right : d'.2 = true := (step_right e (clean_pair _ clean)).1
      refine ⟨d', same, ?_⟩
      have hd : d' = (d'.1, true) := Prod.ext rfl right
      have pair_eq : flipPerm c d' = (d'.1, false) := congrArg (flipPerm c) hd
      have noBoundary : (d'.1, false) ∉ c.legs := pair_eq ▸ clean_pair d' clean'
      rw [hd]
      exact positiveIncoming d'.1 noBoundary
    · exact ⟨(e, true), Equiv.Perm.SameCycle.refl face _, positiveIncoming e (clean_pair _ clean)⟩
  have weights : (∑ d : Dart c, weight d) = 2 * (arity * c.left.length) := by
    have corners : (∑ d : Dart c, weight d) = ∑ x : c.LeftPort, corner x := by
      calc
        _ = ∑ d ∈ Finset.univ.map incoming, weight d := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro d _ outside
          have h : d ∉ Set.range incoming := by
            rintro ⟨x, rfl⟩
            exact outside (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩)
          unfold weight
          exact dite_eq_right h
        _ = _ := by simp only [Finset.sum_map, weightAt]
    rw [corners, ← card_leftPorts arity leftArity]
    have addBack : (∑ x, corner x) + (∑ x, ε (next x)) =
        (∑ _x : c.LeftPort, 2) + ∑ x, ε x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have bound := εBound (next x)
      change 2 + ε x - ε (next x) + ε (next x) = 2 + ε x
      omega
    rw [Equiv.sum_comp next ε, add_left_inj] at addBack
    simpa [Nat.mul_comm] using addBack
  let map := c.toMapCode wf
  let permutation := map.facePermutation (c.toMapCode_wellFormed wf)
  have intertwines (dart : Dart c) : c.dartNumber (face dart) = permutation (c.dartNumber dart) := by
    change c.dartNumber (face dart) = (c.toMapCode wf).faceRotation (c.dartNumber dart)
    simp only [MapCode.faceRotation, Code.toMapCode_pairing, Code.toMapCode_rotation]
    rfl
  have sameCount := Undec.Core.Holant.Source.Permutation.orbitCount_conj_equiv c.dartNumber intertwines
  have mapCount :
      Undec.Core.Holant.Source.Permutation.orbitCount face = (c.toMapCode wf).faceCount :=
    sameCount.trans (map.faceCount_eq_orbitCount (c.toMapCode_wellFormed wf)).symm
  have count := modulus_mul_orbitCount_le_sum_add 5 face boundary weight label difference positive
  rw [mapCount, weights] at count
  exact count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (List.toFinset_card_le c.legs)) _)

/-- In the closed arity-ten case every face contributes to the weight bound,
and every edge contributes one constraint port. -/
theorem five_mul_faceCount_le_of_cycle_support
    {c : Code} {q : ℕ} {p : Palette Qbar q}
    (closed : c.legs = []) (wf : c.WellFormed p)
    (arity : ∀ row ∈ c.left, row.ports.length = 10)
    (a : Fin c.edgeCount → ZMod 5)
    (constant : ∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e')
    (support : ∀ row ∈ c.left, ∀ i : Fin row.ports.length,
      a (row.ports.get i) = (i.val : ZMod 5) ∨ a (row.ports.get i) = (i.val : ZMod 5) + 2) :
    5 * (c.toMapCode wf).faceCount ≤ 2 * c.edgeCount := by
  have count := five_mul_faceCount_le_of_open_cycle_support wf 10 (by decide) arity a constant support
  have edges := (Fintype.card_congr (c.leftPortEquiv p wf closed)).symm
  rw [Fintype.card_fin, card_leftPorts 10 arity] at edges
  rw [← edges, closed, List.length_nil] at count
  simpa using count

end Undec.SingleConstraint
