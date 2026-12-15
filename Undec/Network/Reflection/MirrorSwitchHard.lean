module

public import Undec.Network.Reflection.MirrorSwitch
public import Undec.Network.BlockSelectorCaps

/-! Arbitrary-block selector capping and the hard side of the mirrored switch. -/

@[expose] public section

namespace Undec.Network.MirrorSwitch

open Caps
open EqualitySelectorClosure (HasMarkedBinaryLoop binaryEquality_truthTableHard_of_binary_loop
  allEqualities_truthTableHard_of_binary_loop not_vanishes_of_binary_loop not_finiteType_of_binary_loop)

variable {q : ℕ} {A Γ : Type} (L : Lettering q Γ) (colour : A → Fin q)
  (first second : Finset (Fin q))

/-- A word trivial in the capping presentation gives a marked loop gadget after closing the selector. -/
theorem realizes_binary_loop (dual : A → A) (involutive : Function.Involutive dual)
    (relators : List (List A)) (word : List A) (trivial : wordValue dual {r | r ∈ relators} word = 1)
    (wire : ∀ a, (equality Qbar q 2).onLetters ![L.letter (colour a), L.letter (colour (dual a))] ≠ 0)
    (firstNonempty : first.Nonempty) (secondNonempty : second.Nonempty) :
    HasMarkedBinaryLoop (constraints L colour first second dual relators word) := by
  obtain ⟨picture⟩ := numbered_picture_of_trivial dual involutive _ word trivial
  let p := binaryEqualityPalette (constraints L colour first second dual relators word)
  let label : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  have hub : p.left.get label = tiledSwitch L colour word (BlockSelector.selector Qbar first second).table := rfl
  have tiles (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ i : Fin p.left.length, p.left.get i = L.tile (fun i : Fin row.length => colour (picture.letter (row.get i))) := by
    have mem : row.map picture.letter ∈ relatorOrientations dual relators := by
      rcases picture.internal_words row hr with h | h
      · exact List.mem_append_left _ h
      · obtain ⟨v, hv, eq⟩ := h
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, eq⟩)
    have ht : L.tile (colour ∘ (row.map picture.letter).get) ∈ p.left :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
    exact ⟨i, hi.trans (NumberedPicture.tile_of_row_word L colour picture.letter row).symm⟩
  have useWire (e : ℕ) (r : Row e) (hl : r.label = 0) (ha : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = equality Qbar q 2 := by
    have listed : r.label < p.right.length := by change r.label < 1; omega
    have atWire : p.right.get ⟨r.label, listed⟩ = equality Qbar q 2 := by
      have lookup : p.right[r.label]? = some (equality Qbar q 2) := by rw [hl]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem listed).symm.trans lookup)
    have arity : r.ports.length = (p.right.get ⟨r.label, listed⟩).arity :=
      ha.trans (congrArg Signature.arity atWire).symm
    exact ⟨Or.inl ⟨listed, arity⟩, (r.structuralTensor_eq_listed p listed).trans
      ((r.listedTensor_eq p.right listed arity).trans atWire)⟩
  obtain ⟨c, legal, plane, contains, width, side, scalar, nonzero, value⟩ :=
    picture.attached_binaryWire_realizes L colour p (BlockSelector.selector Qbar first second).table label 0 hub tiles
      useWire wire
  have realizes : c.Realizes p (fun a => scalar * (BlockSelector.selector Qbar first second).table a) := by
    refine ⟨width, legal, plane, ?_, value⟩
    intro dart mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact side i
  let t := (c.closeBoundaryTail 6 j.val).closeBoundaryTail 4 j.val
  refine ⟨t, contains, scalar * ((first.card : Qbar) * second.card), ?_, BlockSelector.complete
    first second scalar realizes j rfl⟩
  exact mul_ne_zero nonzero (mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr firstNonempty))
    (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr secondNonempty)))

/-- A marked cap yields nonvanishing, exact counting hardness, and infinite type in either equality framework. -/
theorem hard_of_binary_loop (P : Presentation q) (two : 2 ≤ q) (implicitEqualities : Bool)
    (dual : A → A) (relators : List (List A)) (word : List A)
    (denotes : P.denotation = palette L colour first second implicitEqualities dual relators word)
    (cap : HasMarkedBinaryLoop (constraints L colour first second dual relators word)) :
    ¬ P.denotation.Vanishes 0 ∧ P.denotation.SharpPHard ∧ ¬ P.denotation.FiniteType := by
  let left := constraints L colour first second dual relators word
  have marked : HasMarkedBinaryLoop P.denotation.left := by
    rw [denotes, palette_left]
    exact cap
  cases implicitEqualities
  · have same : P.binaryEquality.denotation = P.denotation := by
      change (binaryEqualityPalette P.palette.left).map P.intoQbar = _
      rw [denotes]
      have shape : P.denotation.left = left := (congrArg Palette.left denotes).trans
        (palette_left L colour first second false dual relators word)
      have variant : (binaryEqualityPalette P.palette.left).map P.intoQbar =
          binaryEqualityPalette P.denotation.left := by
        simp [Palette.map, binaryEqualityPalette, Presentation.denotation]
      exact variant.trans (congrArg binaryEqualityPalette shape)
    obtain ⟨c, hc, scalar, nonzero, reads⟩ := cap
    have infinite : ¬ (binaryEqualityPalette left).FiniteType :=
      Medial.infinite_type_of_equality_loop two ⟨0, Nat.succ_pos _⟩ rfl nonzero reads
    have hard := P.binaryEquality.sharpPHard_of_truthTableHard
      (binaryEquality_truthTableHard_of_binary_loop P two marked)
    have notVanish : ¬ (binaryEqualityPalette left).Vanishes 0 := by
      let j : Fin (binaryEqualityPalette left).right.length := ⟨0, Nat.succ_pos _⟩
      obtain ⟨valid, value⟩ := reads.closeLoop scalar j rfl
      intro vanish
      have hz := vanish _ valid hc
      have hq : (q : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs : (q : Qbar) + 1 ≠ 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q) : (↑(q + 1) : Qbar) ≠ 0)
      exact mul_ne_zero nonzero (mul_ne_zero hq hs) (value.symm.trans hz)
    exact ⟨denotes.symm ▸ notVanish, same ▸ hard, denotes.symm ▸ infinite⟩
  · have same : P.allEqualities.denotation = P.denotation := by
      change (allEqualitiesPalette P.palette.left).map P.intoQbar = _
      rw [denotes]
      have shape : P.denotation.left = left := (congrArg Palette.left denotes).trans
        (palette_left L colour first second true dual relators word)
      exact congrArg allEqualitiesPalette shape
    have hard := P.allEqualities.sharpPHard_of_truthTableHard
      (allEqualities_truthTableHard_of_binary_loop P two marked)
    exact ⟨denotes.symm ▸ not_vanishes_of_binary_loop (by omega) cap, same ▸ hard,
      denotes.symm ▸ not_finiteType_of_binary_loop two cap⟩

/-- A trivial cap word makes the marked switch nonvanishing, hard, and of infinite type. -/
theorem hard (two : 2 ≤ q) (implicitEqualities : Bool) (dual : A → A) (involutive : Function.Involutive dual)
    (relators : List (List A)) (word : List A) (trivial : wordValue dual {r | r ∈ relators} word = 1)
    (wire : ∀ a, (equality Qbar q 2).onLetters ![L.letter (colour a), L.letter (colour (dual a))] ≠ 0)
    (firstNonempty : first.Nonempty) (secondNonempty : second.Nonempty) :
    let p := palette L colour first second implicitEqualities dual relators word
    ¬ p.Vanishes 0 ∧ p.SharpPHard ∧ ¬ p.FiniteType := by
  have cap := realizes_binary_loop L colour first second dual involutive relators word trivial wire
    firstNonempty secondNonempty
  obtain ⟨P, denotes, _, _⟩ := Presentation.exists_with_constants
    (palette L colour first second implicitEqualities dual relators word) (fun _ : Unit => (0 : Qbar))
  dsimp only
  rw [← denotes]
  exact hard_of_binary_loop L colour first second P two implicitEqualities dual relators word denotes cap

end Undec.Network.MirrorSwitch
