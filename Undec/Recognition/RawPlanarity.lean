module

public import Undec.Recognition.RawCodes

/-! Numbering the rotation and pairing tables of a raw closed code. -/

@[expose] public section

namespace Undec.Recognition.RawClosed

open Undec.Core.Holant.Bridge (dartEquiv_rank)
open MapTables (entry entry_primrec ofFunction)

private def rowTurns (tag : ℕ) (ports : List ℕ) : List (ℕ × ℕ) :=
  (List.range ports.length).map fun i =>
    (2 * entry ports i + tag, 2 * entry ports ((i + 1) % ports.length) + tag)

private theorem rowTurns_primrec : Primrec₂ rowTurns := by
  open Primrec in
  let Input := (ℕ × List ℕ) × ℕ
  have portList : Primrec fun a : Input => a.1.2 := snd.comp fst
  have next : Primrec fun a : Input => (a.2 + 1) % a.1.2.length :=
    nat_mod.comp (succ.comp snd) (list_length.comp portList)
  have rank {i : Input → ℕ} (hi : Primrec i) :
      Primrec fun a => 2 * entry a.1.2 (i a) + a.1.1 :=
    nat_add.comp (nat_mul.comp (const 2) (entry_primrec.comp portList hi)) (fst.comp fst)
  exact (list_map (list_range.comp (list_length.comp snd)) ((rank snd).pair (rank next)).to₂).to₂

private def turns (raw : RawClosed) : List (ℕ × ℕ) :=
  raw.2.1.flatMap (fun row => rowTurns 0 row.2) ++
    raw.2.2.flatMap (fun row => rowTurns 1 row.2)

private theorem turns_primrec : Primrec turns := by
  open Primrec in
  exact list_append.comp
    (list_flatMap (fst.comp snd) (rowTurns_primrec.comp (const 0) (snd.comp snd)).to₂)
    (list_flatMap (snd.comp snd) (rowTurns_primrec.comp (const 1) (snd.comp snd)).to₂)

private def successor (turns : List (ℕ × ℕ)) (dart : ℕ) : ℕ :=
  (((turns.find? fun turn => turn.1 == dart).map Prod.snd).getD 0)

private theorem successor_primrec : Primrec₂ successor := by
  open Primrec in
  have found : Primrec fun a : List (ℕ × ℕ) × ℕ =>
      a.1.find? (fun turn => turn.1 == a.2) :=
    list_find? fst <|
      ((Primrec.eq.comp (fst.comp snd) (snd.comp fst)).decide.of_eq
        (fun _ => rfl)).to₂
  exact (option_getD.comp (option_map found (snd.comp snd).to₂) (const 0)).to₂

/-- Numeric rotation table of a raw network, indexed by dart rank. -/
@[no_expose]
def rotationTable (raw : RawClosed) : List ℕ :=
  (List.range (raw.1 * 2)).map (successor raw.turns)

theorem rotationTable_primrec : Primrec rotationTable := by
  open Primrec in
  exact list_map (list_range.comp (nat_mul.comp fst (const 2)))
    (successor_primrec.comp (turns_primrec.comp fst) snd).to₂

private def flipRank (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1

/-- Numeric pairing table of a raw network. -/
@[no_expose]
def pairingTable (raw : RawClosed) : List ℕ :=
  (List.range (raw.1 * 2)).map flipRank

theorem pairingTable_primrec : Primrec pairingTable := by
  open Primrec in
  have flip : Primrec flipRank :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.id (const 2)) (const 0)) succ
      (nat_sub.comp Primrec.id (const 1))
  exact list_map (list_range.comp (nat_mul.comp fst (const 2))) (flip.comp snd).to₂

private theorem rank_eq (c : Code) (e : Fin c.edgeCount) (side : Bool) :
    (c.dartNumber (e, side)).val = 2 * e.val + if side then 1 else 0 :=
  dartEquiv_rank c.toHolant (e, side)

private theorem entry_map_range {n : ℕ} (f : ℕ → ℕ) (d : Fin n) :
    entry ((List.range n).map f) d.val = f d.val := by
  rw [entry, List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem eq_ofFunction {n : ℕ} (table : List ℕ) (len : table.length = n) (f : Fin n → Fin n)
    (h : ∀ d : Fin n, entry table d.val = (f d).val) : table = ofFunction f := by
  apply List.ext_getElem
  · simpa [ofFunction] using len
  · intro i hi hj
    have e := h ⟨i, by simpa [len] using hi⟩
    rw [entry, List.getD_eq_getElem _ _ hi] at e
    simpa [ofFunction] using e

theorem pairingTable_rawClosed (c : Code) {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) : (rawClosed c).pairingTable = ofFunction (c.toMapCode h).pairing := by
  apply eq_ofFunction
  · simp only [pairingTable, rawClosed, List.length_map, List.length_range]
    rfl
  intro dart
  obtain ⟨⟨e, side⟩, rfl⟩ := c.dartNumber.surjective dart
  change entry ((List.range (c.edgeCount * 2)).map flipRank) (c.dartNumber (e, side)).val = _
  rw [entry_map_range, c.toMapCode_pairing]
  cases side
  · change flipRank (c.dartNumber (e, false)).val = (c.dartNumber (e, true)).val
    simp [rank_eq, flipRank]
  · change flipRank (c.dartNumber (e, true)).val = (c.dartNumber (e, false)).val
    simp [rank_eq, flipRank]

private theorem entry_ports (c : Code) (r : Row c.edgeCount) (i : Fin r.ports.length) :
    entry (r.ports.map Fin.val) i.val = (r.ports.get i).val := by
  rw [entry, List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem numberedRows (c : Code) (side : Bool) (rows : List (Row c.edgeCount)) :
    (rows.map rawRow).flatMap (fun r => rowTurns (if side then 1 else 0) r.2) =
      rows.flatMap fun r => List.ofFn fun i : Fin r.ports.length =>
        ((c.dartNumber (r.ports.get i, side)).val,
          (c.dartNumber (cyclicNext r.ports i, side)).val) := by
  rw [List.flatMap_map]
  congr 1
  funext r
  change rowTurns _ (r.ports.map Fin.val) = _
  apply List.ext_getElem
  · simp [rowTurns]
  · intro j hj hk
    have hlt : j < r.ports.length := by simpa using hk
    have next : (j + 1) % r.ports.length < r.ports.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hlt)
    simp only [rowTurns, List.getElem_map, List.getElem_range, List.length_map, List.getElem_ofFn,
      rank_eq, cyclicNext]
    change (2 * entry (r.ports.map Fin.val) (⟨j, hlt⟩ : Fin _).val + _,
      2 * entry (r.ports.map Fin.val) (⟨_, next⟩ : Fin _).val + _) = _
    rw [entry_ports, entry_ports]

private theorem turns_rawClosed (c : Code) : (rawClosed c).turns =
    (c.left.flatMap fun r => List.ofFn fun i : Fin r.ports.length =>
      ((c.dartNumber (r.ports.get i, false)).val, (c.dartNumber (cyclicNext r.ports i, false)).val)) ++
    (c.right.flatMap fun r => List.ofFn fun i : Fin r.ports.length =>
      ((c.dartNumber (r.ports.get i, true)).val, (c.dartNumber (cyclicNext r.ports i, true)).val)) := by
  have left := numberedRows c false c.left
  have right := numberedRows c true c.right
  exact congrArg₂ List.append left right

private theorem turn_value (c : Code) {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p)
    (dart : Dart c) (t : ℕ × ℕ) (ht : t ∈ (rawClosed c).turns)
    (hfirst : t.1 = (c.dartNumber dart).val) :
    t.2 = (c.dartNumber (c.canonicalRotation h dart)).val := by
  rw [turns_rawClosed] at ht
  have transfer (side : Bool) (r : Row c.edgeCount) (i : Fin r.ports.length)
      (src : (c.dartNumber (r.ports.get i, side)).val = (c.dartNumber dart).val)
      (rot : c.canonicalRotation h (r.ports.get i, side) = (cyclicNext r.ports i, side)) :
      (c.dartNumber (cyclicNext r.ports i, side)).val =
        (c.dartNumber (c.canonicalRotation h dart)).val := by
    have equal := c.dartNumber.injective (Fin.ext src)
    rw [← equal, rot]
  rcases List.mem_append.mp ht with hl | hr
  · obtain ⟨r, hrow, hi⟩ := List.mem_flatMap.mp hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
    exact transfer false r i hfirst ((c.canonicalRotation_matches h).1 r hrow i)
  · obtain ⟨r, hrow, hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
    exact transfer true r i hfirst ((c.canonicalRotation_matches h).2.1 r hrow i)

private theorem turn_exists (c : Code) {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p)
    (closed : c.legs = []) (dart : Dart c) :
    ∃ t ∈ (rawClosed c).turns, t.1 = (c.dartNumber dart).val := by
  obtain ⟨edge, side⟩ := dart
  have existsOnSide (rows : List (Row c.edgeCount)) (side : Bool)
      (count : (sidePorts rows).count edge = 1) :
      ∃ t ∈ rows.flatMap (fun r => List.ofFn fun i : Fin r.ports.length =>
        ((c.dartNumber (r.ports.get i, side)).val,
          (c.dartNumber (cyclicNext r.ports i, side)).val)), t.1 = (c.dartNumber (edge, side)).val := by
    have hm : edge ∈ sidePorts rows := List.count_pos_iff.mp (by simp [count])
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact ⟨_, List.mem_flatMap.mpr ⟨r, hr, List.mem_ofFn.mpr ⟨i, rfl⟩⟩, rfl⟩
  rw [turns_rawClosed]
  cases side
  · obtain ⟨t, ht, he⟩ := existsOnSide c.left false (by simpa [closed] using (h.2.2 edge).1)
    exact ⟨t, List.mem_append_left _ ht, he⟩
  · obtain ⟨t, ht, he⟩ := existsOnSide c.right true (by simpa [closed] using (h.2.2 edge).2.1)
    exact ⟨t, List.mem_append_right _ ht, he⟩

theorem rotationTable_rawClosed (c : Code) {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (closed : c.legs = []) :
    (rawClosed c).rotationTable = ofFunction (c.toMapCode h).rotation := by
  apply eq_ofFunction
  · simp only [rotationTable, rawClosed, List.length_map, List.length_range]
    rfl
  intro index
  obtain ⟨dart, rfl⟩ := c.dartNumber.surjective index
  change entry ((List.range (c.edgeCount * 2)).map (successor (rawClosed c).turns))
    (c.dartNumber dart).val = _
  rw [entry_map_range, c.toMapCode_rotation, successor]
  cases found : (rawClosed c).turns.find? (fun t => t.1 == (c.dartNumber dart).val) with
  | none =>
    obtain ⟨t, ht, htfirst⟩ := turn_exists c h closed dart
    exact (List.find?_eq_none.mp found t ht (by simp [htfirst])).elim
  | some t =>
    have hfirst : (t.1 == (c.dartNumber dart).val) = true :=
      List.find?_some (p := fun u : ℕ × ℕ => u.1 == (c.dartNumber dart).val) (a := t) found
    exact turn_value c h dart t (List.mem_of_find?_eq_some found)
      (beq_iff_eq.mp hfirst)

/-- The planar test on the raw code's two dart tables. -/
def Plane (raw : RawClosed) : Prop :=
  MapTables.Planar (raw.1 * 2) raw.rotationTable raw.pairingTable

theorem plane_primrec : PrimrecPred Plane :=
  MapTables.planar_primrec.comp <| (Primrec.nat_mul.comp Primrec.fst (Primrec.const 2)).pair
    (rotationTable_primrec.pair pairingTable_primrec)

theorem plane_rawClosed_iff (c : Code) {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (closed : c.legs = []) :
    (rawClosed c).Plane ↔ c.IsPlane := by
  unfold Plane
  rw [rotationTable_rawClosed c h closed, pairingTable_rawClosed c h]
  exact (MapTables.planar_iff _ (c.toMapCode_wellFormed h)).trans (c.isPlane_iff_toMapCode h).symm

theorem plane_iff_toCode (raw : RawClosed) {K : Type} {q : ℕ} {p : Palette K q}
    (h : raw.InRange) (wf : raw.toCode.WellFormed p) :
    raw.Plane ↔ raw.toCode.IsPlane := by
  simpa only [rawClosed_toCode raw h] using plane_rawClosed_iff raw.toCode wf rfl

end Undec.Recognition.RawClosed
