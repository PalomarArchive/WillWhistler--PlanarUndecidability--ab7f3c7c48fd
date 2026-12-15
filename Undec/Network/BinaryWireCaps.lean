module

public import Undec.Network.CapAttachment

/-! Cap realization with a fixed binary wire, including equality. -/

@[expose] public section

namespace Undec.Network.Caps.NumberedPicture

variable {A Γ : Type} {q : ℕ} {dual : A → A} {allowed : Set (List A)} {word : List A}

private theorem tile_congr_arity (L : Lettering q Γ) {k l : ℕ}
    (h : k = l) (a : Fin k → Fin q) (b : Fin l → Fin q) (same : ∀ i, a (Fin.cast h.symm i) = b i) :
    L.tile a = L.tile b := by
  subst l
  have hab : a = b := funext same
  rw [hab]

/-- The tile at a row is the tile of the word read along that row. -/
theorem tile_of_row_word {D : Type} (L : Lettering q Γ) (colour : A → Fin q)
    (letter : D → A) (row : List D) :
    L.tile (fun i => colour (letter (row.get i))) =
      L.tile (fun i => colour ((row.map letter).get i)) := by
  refine tile_congr_arity L (List.length_map _).symm _ _ fun i => ?_
  simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]

private theorem onLetters_replace {S T : Signature Qbar q} (h : S = T)
    (letters : Fin S.arity → Fin q → Qbar) :
    S.onLetters letters = T.onLetters (letters ∘ Fin.cast (congrArg Signature.arity h).symm) := by
  subst T
  rfl

/-- A numbered picture and the matching palette rows realize the payload at the hub. -/
theorem attached_wire_realizes_with_arity (P : NumberedPicture dual allowed word)
    (L : Lettering q Γ) (colour : A → Fin q) (palette : Palette Qbar q) {extra : ℕ}
    (payload : (Fin extra → Fin q) → Qbar) (hub : Fin palette.left.length) (wireLabel : ℕ)
    (wire : (Fin 2 → Fin q) → Qbar)
    (hhub : palette.left.get hub = tiledSwitch L colour word payload)
    (tiles : ∀ row ∈ P.internalDarts, ∃ j : Fin palette.left.length,
      palette.left.get j = L.tile (fun i : Fin row.length => colour (P.letter (row.get i))))
    (wires : ∀ e (r : Row e), r.label = wireLabel → r.ports.length = 2 →
      r.ValidStructural palette ∧ r.structuralTensor palette = ⟨2, wire⟩)
    (pairing : ∀ a : A, (⟨2, wire⟩ : Signature Qbar q).onLetters
      ![L.letter (colour a), L.letter (colour (dual a))] ≠ 0) :
    ∃ c : Code, c.WellFormed palette ∧ c.IsPlane ∧ c.Contains hub.val ∧
      (∀ r ∈ c.right, r.ports.length = 2) ∧
      ∃ width : c.legs.length = extra, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue palette c output = scalar * payload (output ∘ (finCongr width).symm) := by
  classical
  let label (row : List (Fin P.map.dartCount)) :=
    if hr : row ∈ P.internalDarts then (tiles row hr).choose.val else 0
  let cap := P.capCode label wireLabel
  have tile_ok (row : List (Fin P.map.dartCount)) (hr : row ∈ P.internalDarts) :
      (⟨label row, row⟩ : Row P.map.dartCount).Valid palette.left := by
    let j := (tiles row hr).choose
    have hj : label row = j.val := dite_eq_left hr
    have length : (palette.left.get j).arity = row.length :=
      congrArg Signature.arity (tiles row hr).choose_spec
    change ∃ h : label row < palette.left.length,
      row.length = (palette.left.get ⟨label row, h⟩).arity
    refine ⟨hj.symm ▸ j.isLt, ?_⟩
    have he : (⟨label row, hj.symm ▸ j.isLt⟩ : Fin palette.left.length) = j := Fin.ext hj
    rw [he, length]
  have wire_ok (w : P.Wire) :
      (⟨wireLabel, P.wireDarts w⟩ : Row P.map.dartCount).ValidStructural palette :=
    (wires _ _ rfl rfl).1
  have legal : cap.WellFormed palette := P.capCode_wellFormed label wireLabel palette tile_ok wire_ok
  have tile_factor : ∀ row ∈ cap.left, row.listedTensor palette.left =
      L.tile (row.onPorts (P.capLetters label wireLabel colour)) := by
    intro row hr
    obtain ⟨darts, hdarts, rfl⟩ := List.mem_map.mp hr
    let j := (tiles darts hdarts).choose
    obtain ⟨hl, ha⟩ := tile_ok darts hdarts
    let r : Row P.map.dartCount := ⟨label darts, darts⟩
    have hlisted : r.listedTensor palette.left = palette.left.get j := by
      refine (r.listedTensor_eq palette.left hl ha).trans ?_
      exact congrArg palette.left.get (Fin.ext (dite_eq_left hdarts))
    exact hlisted.trans (tiles darts hdarts).choose_spec
  have wire_factor : ∀ row ∈ cap.right,
      cap.structuralFactor L palette row (P.capLetters label wireLabel colour) ≠ 0 := by
    intro row hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    let r : Row P.map.dartCount := ⟨wireLabel, P.wireDarts w⟩
    let a := P.letter w.val
    let S : Signature Qbar q := ⟨2, wire⟩
    have eq : r.structuralTensor palette = S := (wires _ r rfl rfl).2
    have hf : cap.structuralFactor L palette r (P.capLetters label wireLabel colour) =
        S.onLetters ![L.letter (colour a), L.letter (colour (dual a))] := by
      refine (onLetters_replace eq _).trans (congrArg S.onLetters ?_)
      change (fun i : Fin 2 => L.letter (r.onPorts (P.capLetters label wireLabel colour) i)) = _
      funext i
      fin_cases i
      · rfl
      · change L.letter (colour (P.letter (P.map.pairing w.val))) = L.letter (colour (dual a))
        rw [P.letter_pair]
    exact hf.symm ▸ pairing a
  obtain ⟨hwell, hplane, hside, scalar, hscalar, hvalue⟩ :=
    P.attached_cap_realizes label wireLabel L colour palette payload hub hhub legal tile_factor wire_factor
  let c := cap.attachAtConstraintBoundary extra hub.val
  have present : c.Contains hub.val :=
    ⟨cap.hubRow extra hub.val, List.mem_cons_self, rfl⟩
  have binary : ∀ r ∈ c.right, r.ports.length = 2 := by
    intro r hr
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hr
    obtain ⟨wire, _, rfl⟩ := List.mem_map.mp hold
    rfl
  exact ⟨c, hwell, hplane, present, binary, cap.attachAtConstraintBoundary_legs_length extra hub.val,
    hside, scalar, hscalar, hvalue⟩

/-- A cap from a numbered picture with equality as the binary wire. -/
theorem attached_binaryWire_realizes_with_arity (P : NumberedPicture dual allowed word)
    (L : Lettering q Γ) (colour : A → Fin q) (palette : Palette Qbar q) {extra : ℕ}
    (payload : (Fin extra → Fin q) → Qbar) (hub : Fin palette.left.length) (wireLabel : ℕ)
    (hhub : palette.left.get hub = tiledSwitch L colour word payload)
    (tiles : ∀ row ∈ P.internalDarts, ∃ j : Fin palette.left.length,
      palette.left.get j = L.tile (fun i : Fin row.length => colour (P.letter (row.get i))))
    (wires : ∀ e (r : Row e), r.label = wireLabel → r.ports.length = 2 →
      r.ValidStructural palette ∧ r.structuralTensor palette = equality Qbar q 2)
    (pairing : ∀ a : A, (equality Qbar q 2).onLetters ![L.letter (colour a), L.letter (colour (dual a))] ≠ 0) :
    ∃ c : Code, c.WellFormed palette ∧ c.IsPlane ∧ c.Contains hub.val ∧
      (∀ r ∈ c.right, r.ports.length = 2) ∧
      ∃ width : c.legs.length = extra, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue palette c output = scalar * payload (output ∘ (finCongr width).symm) :=
  P.attached_wire_realizes_with_arity L colour palette payload hub wireLabel
    (equality Qbar q 2).table hhub tiles wires pairing

/-- The cap realizes the payload with the indicated switch present. -/
theorem attached_binaryWire_realizes (P : NumberedPicture dual allowed word)
    (L : Lettering q Γ) (colour : A → Fin q) (palette : Palette Qbar q) {extra : ℕ}
    (payload : (Fin extra → Fin q) → Qbar) (hub : Fin palette.left.length) (wireLabel : ℕ)
    (hhub : palette.left.get hub = tiledSwitch L colour word payload)
    (tiles : ∀ row ∈ P.internalDarts, ∃ j : Fin palette.left.length,
      palette.left.get j = L.tile (fun i : Fin row.length => colour (P.letter (row.get i))))
    (wires : ∀ e (r : Row e), r.label = wireLabel → r.ports.length = 2 →
      r.ValidStructural palette ∧ r.structuralTensor palette = equality Qbar q 2)
    (pairing : ∀ a : A, (equality Qbar q 2).onLetters ![L.letter (colour a), L.letter (colour (dual a))] ≠ 0) :
    ∃ c : Code, c.WellFormed palette ∧ c.IsPlane ∧ c.Contains hub.val ∧
      ∃ width : c.legs.length = extra, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue palette c output = scalar * payload (output ∘ (finCongr width).symm) := by
  obtain ⟨c, h, hp, hc, _, rest⟩ :=
    P.attached_binaryWire_realizes_with_arity L colour palette payload hub wireLabel hhub tiles wires pairing
  exact ⟨c, h, hp, hc, rest⟩

end Undec.Network.Caps.NumberedPicture
