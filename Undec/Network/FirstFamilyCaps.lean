module

public import Undec.Network.FirstFamilyPalette
public import Undec.Network.BinaryWireCaps

/-! Closing the test-string end of a first-family switch. -/

@[expose] public section

namespace Undec.FirstFamily

open SmallPresentationStatements (FP)
open BooleanTensors Network.Caps

variable {n m : ℕ} (P : FP n m)

private theorem picture_row_mem {word : List (Fin (alphabetSize n))}
    (picture : NumberedPicture dual (orientedRelators dual {v | v ∈ relatorWords P}) word)
    (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
    row.map picture.letter ∈ backgroundWords P := by
  rcases picture.internal_words row hr with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨v, hv, hvrow⟩ := h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, hvrow⟩)

/-- If the input word is trivial, the palette realizes a nonzero multiple of its paired loop payload. -/
theorem palette_realizes_payload (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.WellFormed (palette P Qbar w) ∧ c.IsPlane ∧ c.Contains 0 ∧
      (∀ r ∈ c.right, r.ports.length = 2) ∧
      ∃ width : c.legs.length = 4, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue (palette P Qbar w) c output =
            scalar * (payload Qbar dual).table (output ∘ (finCongr width).symm) := by
  obtain ⟨picture⟩ := testString_picture P w hw
  let L := Lettering.standard (alphabetSize n) (degree P)
  let p := palette P Qbar w
  let label : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  have hub : p.left.get label = tiledSwitch L id (testString w) (payload Qbar dual).table :=
    signature_eq_tiledSwitch (degree P) w
  have tile (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ j : Fin p.left.length, p.left.get j = L.tile (fun i : Fin row.length => id (picture.letter (row.get i))) := by
    have hw := picture_row_mem P picture row hr
    have ht : tensor Qbar (wordGate (row.map picture.letter)) ∈ p.left :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hw)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
    exact ⟨j, hj.trans ((Lettering.standard_wordTile (degree P) _).trans
      (NumberedPicture.tile_of_row_word L id picture.letter row).symm)⟩
  have wire (e : ℕ) (r : Row e) (hl : r.label = 0) (ha : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = pairing Qbar dual := by
    have listed : r.label < p.right.length := by change r.label < 1; omega
    have atWire : p.right.get ⟨r.label, listed⟩ = pairing Qbar dual := by
      have lookup : p.right[r.label]? = some (pairing Qbar dual) := by rw [hl]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem listed).symm.trans lookup)
    have arity : r.ports.length = (p.right.get ⟨r.label, listed⟩).arity :=
      ha.trans (congrArg Signature.arity atWire).symm
    exact ⟨Or.inl ⟨listed, arity⟩, (r.structuralTensor_eq_listed p listed).trans
      ((r.listedTensor_eq p.right listed arity).trans atWire)⟩
  have compatible (a : Fin (alphabetSize n)) :
      (pairing Qbar dual).onLetters ![L.letter (id a), L.letter (id (dual a))] ≠ 0 := by
    have tuple : (fun j : Fin 2 => L.letter (![a, dual a] j)) = ![L.letter a, L.letter (dual a)] := by
      funext i
      fin_cases i <;> rfl
    have one : (pairing Qbar dual).onLetters (fun j : Fin 2 => L.letter (![a, dual a] j)) = 1 :=
      (pairing_on_standard (degree P) dual ![a, dual a]).trans (ite_eq_left rfl)
    intro zero
    exact one_ne_zero (one.symm.trans ((congrArg (pairing Qbar dual).onLetters tuple).trans zero))
  exact picture.attached_wire_realizes_with_arity L id p (payload Qbar dual).table label 0
    (pairing Qbar dual).table hub tile wire compatible

/-- The capping witness over the exact coded family. -/
theorem family_realizes_payload (w : Word n) (hw : P.wordProblem w) :
    let S := (setting n).family (background P) (switch w)
    ∃ c : Code, c.WellFormed S ∧ c.IsPlane ∧ c.Contains 0 ∧
      (∀ r ∈ c.right, r.ports.length = 2) ∧
      ∃ width : c.legs.length = 4, (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
          gadgetValue S c output = scalar * (payload Qbar dual).table (output ∘ (finCongr width).symm) := by
  dsimp only
  rw [family_eq]
  exact palette_realizes_payload P w hw

end Undec.FirstFamily
