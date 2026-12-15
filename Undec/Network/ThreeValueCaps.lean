module

public import Undec.Network.StandardPalettes
public import Undec.Network.PresentedCaps
public import Undec.Network.BinaryWireCaps

/-! The cap for the switching palette on three values. -/

@[expose] public section

namespace Undec.ThreeValues

open SmallPresentationStatements (FP)
open Network.Caps
open BooleanTensors StandardSwitch

set_option allowUnsafeReducibility true in
attribute [local reducible] holantSetting

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

private theorem selector_switch_eq {Γ : Type} (deg : Fin 3 → Γ) (w : Word n) :
    signature Qbar w = tiledSwitch (Lettering.standard 3 deg) id (ThreeInvolutions.testString w)
      (selectorThree Qbar).table := by
  let word := ThreeInvolutions.testString w
  apply congrArg (Signature.mk (word.length + 6))
  funext x
  change (if switchGate word (selectingGate 3) x then (1 : Qbar) else 0) =
    ((Lettering.standard 3 deg).tile word.get).table (x ∘ Fin.castAdd 6) *
      (selectorThree Qbar).table (x ∘ Fin.natAdd word.length)
  have tile_value (a : Fin word.length → Fin 3) : ((Lettering.standard 3 deg).tile word.get).table a =
      if wordGate word a then (1 : Qbar) else 0 := by
    have matchWord : List.ofFn a = word ↔ ∀ i, a i = word.get i := by
      constructor
      · intro h
        exact congrFun (List.ofFn_inj.mp (h.trans (List.ofFn_get word).symm))
      · intro h
        exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get word)
    simp [Lettering.tile, Lettering.standard_letter, wordGate, matchWord, Fintype.prod_boole, eq_comm]
  calc
    _ = (if wordGate word (x ∘ Fin.castAdd 6) then (1 : Qbar) else 0) *
        (selectorThree Qbar).table (x ∘ Fin.natAdd word.length) := by
      cases hw : wordGate word (x ∘ Fin.castAdd 6) <;>
        cases hs : selectingGate 3 (x ∘ Fin.natAdd word.length) <;>
          simp [switchGate, tensor, selectorThree, hw, hs]
    _ = _ := congrArg (· * (selectorThree Qbar).table (x ∘ Fin.natAdd word.length))
      (tile_value (x ∘ Fin.castAdd 6)).symm

private theorem picture_row_mem {word : List (Fin 3)}
    (picture : NumberedPicture id (orientedRelators id (Set.range (ThreeInvolutions.cappingString P))) word)
    (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
    row.map picture.letter ∈ backgroundWords P := by
  rcases picture.internal_words row hr with h | h
  · obtain ⟨i, hiWord⟩ := h
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, hiWord⟩)
  · obtain ⟨v, ⟨i, rfl⟩, h⟩ := h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩,
      by simpa only [inverseWord, List.map_id] using h⟩)

include hn hi in
/-- A nonzero planar cap leaves any payload following the three-value test tile. -/
theorem palette_realizes_payload (w : Word n) (hw : P.wordProblem w) {extra : ℕ}
    (F : (Fin extra → Fin 3) → Qbar) (switchTensor : Signature Qbar 3)
    (same : switchTensor = tiledSwitch (Lettering.standard 3 (fun _ => ())) id (ThreeInvolutions.testString w) F) :
    let p := binaryEqualityPalette
      (switchTensor :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word)))
    ∃ c : Code, c.WellFormed p ∧ c.IsPlane ∧ c.Contains 0 ∧
      ∃ width : c.legs.length = extra, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue p c output = scalar * F (output ∘ (finCongr width).symm) := by
  obtain ⟨picture⟩ := ThreeInvolutions.testString_picture P hn hi w hw
  let deg : Fin 3 → Unit := fun _ => ()
  let L := Lettering.standard 3 deg
  let p := binaryEqualityPalette (switchTensor :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word)))
  let label : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  have hub : p.left.get label = tiledSwitch L id (ThreeInvolutions.testString w) F := same
  have tile (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ j : Fin p.left.length, p.left.get j = L.tile (fun i : Fin row.length => id (picture.letter (row.get i))) := by
    have hm := picture_row_mem P picture row hr
    have ht : tensor Qbar (wordGate (row.map picture.letter)) ∈ p.left :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
    refine ⟨j, hj.trans ((Lettering.standard_wordTile deg _).trans ?_)⟩
    exact (NumberedPicture.tile_of_row_word L id picture.letter row).symm
  have wire (e : ℕ) (r : Row e) (hl : r.label = 0) (ha : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = equality Qbar 3 2 := by
    have listed : r.label < p.right.length := by change r.label < 1; omega
    have atWire : p.right.get ⟨r.label, listed⟩ = equality Qbar 3 2 := by
      have lookup : p.right[r.label]? = some (equality Qbar 3 2) := by rw [hl]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem listed).symm.trans lookup)
    have arity : r.ports.length = (p.right.get ⟨r.label, listed⟩).arity :=
      ha.trans (congrArg Signature.arity atWire).symm
    exact ⟨Or.inl ⟨listed, arity⟩, (r.structuralTensor_eq_listed p listed).trans
      ((r.listedTensor_eq p.right listed arity).trans atWire)⟩
  have pairing (a : Fin 3) : (equality Qbar 3 2).onLetters ![L.letter (id a), L.letter (id (id a))] ≠ 0 := by
    have hwire : (equality Qbar 3 2).onLetters ![L.letter (id a), L.letter (id (id a))] = 1 := by
      calc
        _ = (equality Qbar 3 2).table ![a, a] := Lettering.standard_onLetters deg _ _
        _ = _ := by simp [equality, Fin.forall_fin_succ]
    rw [hwire]
    exact one_ne_zero
  exact picture.attached_binaryWire_realizes L id p F label 0 hub tile wire pairing

include hn hi in
/-- A nonzero planar cap of the three-value switch leaves its six-port selector. -/
theorem palette_realizes_selector (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.WellFormed (palette P Qbar w) ∧ c.IsPlane ∧ c.Contains 0 ∧
      ∃ width : c.legs.length = 6, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue (palette P Qbar w) c output =
            scalar * (selectorThree Qbar).table (output ∘ (finCongr width).symm) :=
  palette_realizes_payload P hn hi w hw (selectorThree Qbar).table (signature Qbar w)
    (selector_switch_eq (fun _ => ()) w)

include hn hi in
/-- The exact coded family realizes the selector on each trivial input. -/
theorem family_realizes_selector (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.WellFormed (holantSetting.family (background P) (switch w)) ∧ c.IsPlane ∧ c.Contains 0 ∧
      ∃ width : c.legs.length = 6, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue (holantSetting.family (background P) (switch w)) c output =
            scalar * (selectorThree Qbar).table (output ∘ (finCongr width).symm) := by
  simpa only [family_eq P w] using palette_realizes_selector P hn hi w hw

end Undec.ThreeValues
