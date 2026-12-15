module

public import Undec.Network.SixValuePalette
public import Undec.Network.EqualityLoopHard
public import Undec.Network.BinaryWireCaps

/-! The six-value cap and its three hard-side consequences. -/

@[expose] public section

namespace Undec.SixValues

open SmallPresentationStatements (FP)
open Network.Caps
open Network.EqualitySelectorClosure (HasMarkedBinaryLoop allEqualities_truthTableHard_of_binary_loop
  not_vanishes_of_binary_loop not_finiteType_of_binary_loop)
open ThreeInvolutions (PresentationData letters cappingString testString)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "L" => lettering (letters (PresentationData P hn hi))

private theorem picture_row_mem {word : List (Fin 3)}
    (picture : NumberedPicture id (orientedRelators id (Set.range (cappingString P))) word)
    (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
    row.map picture.letter ∈ backgroundWords P := by
  rcases picture.internal_words row hr with h | h
  · obtain ⟨i, hiWord⟩ := h
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, hiWord⟩)
  · obtain ⟨v, ⟨i, rfl⟩, h⟩ := h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩,
      by simpa only [inverseWord, List.map_id] using h⟩)

include hn hi in
/-- The six-value cap exposes the four-port loop at the marked switch. -/
theorem palette_realizes_loop (w : Word n) (hw : P.wordProblem w) : HasMarkedBinaryLoop (palette P Qbar w).left := by
  obtain ⟨picture⟩ := ThreeInvolutions.testString_picture P hn hi w hw
  let p := binaryEqualityPalette (palette P Qbar w).left
  let label : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  have hub : p.left.get label = tiledSwitch L activeLetter (testString w) (payload Qbar).table :=
    tileLoop_eq_tiledSwitch (letters (PresentationData P hn hi)) _
  have tiles (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ j : Fin p.left.length, p.left.get j = (L).tile (fun i : Fin row.length => activeLetter (picture.letter (row.get i))) := by
    have mem := picture_row_mem P picture row hr
    have htile : wordTile Qbar (row.map picture.letter) ∈ p.left :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp htile
    refine ⟨j, hj.trans ((wordTile_eq_tile (letters (PresentationData P hn hi)) _).trans ?_)⟩
    exact (NumberedPicture.tile_of_row_word L activeLetter picture.letter row).symm
  have wire (e : ℕ) (r : Row e) (hl : r.label = 0) (ha : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = equality Qbar 6 2 := by
    have listed : r.label < p.right.length := by change r.label < 1; omega
    have atWire : p.right.get ⟨r.label, listed⟩ = equality Qbar 6 2 := by
      have lookup : p.right[r.label]? = some (equality Qbar 6 2) := by rw [hl]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem listed).symm.trans lookup)
    have arity : r.ports.length = (p.right.get ⟨r.label, listed⟩).arity :=
      ha.trans (congrArg Signature.arity atWire).symm
    exact ⟨Or.inl ⟨listed, arity⟩, (r.structuralTensor_eq_listed p listed).trans
      ((r.listedTensor_eq p.right listed arity).trans atWire)⟩
  have pair (i : Fin 3) :
      (equality Qbar 6 2).onLetters ![(L).letter (activeLetter i), (L).letter (activeLetter (id i))] ≠ 0 :=
    (binaryEquality_active_value (letters (PresentationData P hn hi)) i).trans_ne (by norm_num)
  obtain ⟨c, valid, plane, present, _, width, side, scalar, nz, value⟩ :=
    picture.attached_binaryWire_realizes_with_arity L activeLetter p (payload Qbar).table label 0 hub tiles wire pair
  refine ⟨c, present, scalar, nz, width, valid, plane, ?_, value⟩
  intro dart hd
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  exact side i

include hn hi in
theorem workingPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (workingPresentation P w) := by
  let working := workingPresentation P w
  have marked : HasMarkedBinaryLoop working.denotation.left := by
    rw [workingPresentation_denotation]
    exact palette_realizes_loop P hn hi w trivial
  exact allEqualities_truthTableHard_of_binary_loop working (by decide) marked

include hn hi in
/-- A trivial input gives a nonvanishing switch, exact hardness, and infinite type. -/
theorem hard (w : Word n) (trivial : P.wordProblem w) :
    let S := setting.family (background P) (switch w)
    ¬ S.Vanishes 0 ∧ S.SharpPHard ∧ ¬ S.FiniteType := by
  rw [family_eq]
  have marked := palette_realizes_loop P hn hi w trivial
  have denotation := workingPresentation_denotation P w
  refine ⟨not_vanishes_of_binary_loop (by decide) marked, ?_, not_finiteType_of_binary_loop (by decide) marked⟩
  rw [← denotation]
  exact (workingPresentation P w).sharpPHard_of_truthTableHard
    (workingPresentation_truthTableHard P hn hi w trivial)

end Undec.SixValues
