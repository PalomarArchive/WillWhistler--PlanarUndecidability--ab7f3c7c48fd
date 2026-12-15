module

public import Undec.Network.Reflection.ThreePalette
public import Undec.Network.PresentedCaps
public import Undec.Network.BinaryWireCaps
public import Undec.Network.EqualitySelectorHard
public import Undec.Network.NonzeroCaps
public import Undec.Medial.LoopChains

/-! Capping the reflected three-value switch and closing its two selecting pairs. -/

@[expose] public section

namespace Undec.Reflection.Three

open SmallPresentationStatements (FP Word)
open ReflectedHNN (threeDual threePositive threeCode threeTestString threeCappingString)
open Network.Caps
open Network.EqualitySelectorClosure (payload repeated table_payload)
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] reflectionHolantSetting

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (i : Qbar) (hiRoot : IsPrimitiveRoot i 4)

include hn hi in
private theorem capping_picture (w : Word n) (hw : P.wordProblem w) :
    Nonempty (NumberedPicture threeDual (orientedRelators threeDual (Set.range (threeCappingString P)))
      (threeTestString w)) := by
  apply numbered_picture_of_trivial threeDual ReflectedHNN.threeDual_involutive
  let rels := Set.range (threeCappingString P)
  have hrel (j : Fin (m + m + 1)) :
      wordValue threeDual rels (interpretWord threePositive threeDual ((ReflectedHNN.presentation P).relator j)) = 1 := by
    have he := wordValue_eq_one_of_rel threeDual rels (show threeCappingString P j ∈ rels from ⟨j, rfl⟩)
    have neutral : wordValue threeDual rels [2, 2] = 1 := wordValue_duality threeDual rels 2
    rw [threeCappingString, wordValue_append, neutral, mul_one] at he
    exact he
  exact wordValue_of_presentation (ReflectedHNN.presentation P) threePositive threeDual rels hrel
    (ReflectedHNN.testCode w) (ReflectedHNN.testCode_trivial P hn hi w hw)

private theorem row_mem_background {word : List (Fin 3)}
    (pic : NumberedPicture threeDual (orientedRelators threeDual (Set.range (threeCappingString P))) word)
    (row : List (Fin pic.map.dartCount)) (hr : row ∈ pic.internalDarts) : row.map pic.letter ∈ backgroundWords P := by
  apply List.mem_append_left
  rcases pic.internal_words row hr with h | h
  · obtain ⟨j, hj⟩ := h
    exact List.mem_flatMap.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, by simp [hj]⟩
  · obtain ⟨u, ⟨j, rfl⟩, hj⟩ := h
    exact List.mem_flatMap.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, by simp [hj]⟩

include hn hi hiRoot in
/-- The literal cap retains the original switch and realizes its eight-port selector. -/
theorem realizes_selector (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
      c.Realizes (family i P w) (fun a => scalar * (Fourier.selector 2 1).table a) := by
  obtain ⟨picture⟩ := capping_picture P hn hi w hw
  let degree : Fin 3 → Unit := fun _ => ()
  let L := lettering i (fourthRoot_sq i hiRoot) degree
  let p := family i P w
  let label : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  have hub : p.left.get label = tiledSwitch L id (threeTestString w) (Fourier.selector 2 1).table :=
    tensor_switchCode i hiRoot degree (threeTestString w)
  have tile (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ j : Fin p.left.length, p.left.get j = L.tile (fun t : Fin row.length => id (picture.letter (row.get t))) := by
    have hm := row_mem_background P picture row hr
    have ht : L.tile (row.map picture.letter).get ∈ p.left := by
      unfold p family
      rw [Setting.reflectionFamily_left, background_left i hiRoot degree P]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
    exact ⟨j, hj.trans (NumberedPicture.tile_of_row_word L id picture.letter row).symm⟩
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
  obtain ⟨c, wellFormed, plane, contains, width, side, scalar, nz, value⟩ :=
    picture.attached_binaryWire_realizes L id p (Fourier.selector 2 1).table label 0 hub tile wire
      (equality_dual_ne_zero i (fourthRoot_sq i hiRoot) degree)
  exact ⟨c, contains, scalar, nz, width, wellFormed, plane, fun _ hd => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hd
    exact hj ▸ side j, value⟩

/-- The same zero-one selector over an exact coefficient field. -/
def selector (K : Type) [Semiring K] : Signature K 3 :=
  ⟨8, fun a => (Fourier.selectorEntry (m := 2) (n := 1) a : K)⟩

private theorem left_block (x : Fin 3) : ((Fourier.blockNumber 2 1).symm x).isLeft = decide (x.val < 2) := by
  fin_cases x <;> decide

private theorem selector_joined_table {K : Type} [Semiring K] (a : Fin 4 → Fin 3) (x y : Fin 3) :
    (selector K).table (Fin.append a ![x, x, y, y]) =
      (if x.val < 2 ∧ 2 ≤ y.val then (if a 0 = a 3 ∧ a 1 = a 2 then 1 else 0) else 0) +
      (if 2 ≤ x.val ∧ y.val < 2 then (if a 0 = a 1 ∧ a 2 = a 3 then 1 else 0) else 0) := by
  have appended : Fin.append a ![x, x, y, y] = ![a 0, a 1, a 2, a 3, x, x, y, y] := by
    funext j
    fin_cases j <;> rfl
  have hleft : Fourier.selectorTerm (m := 2) (n := 1) true (Fin.append a ![x, x, y, y]) =
      decide ((a 0 = a 3 ∧ a 1 = a 2) ∧ (x.val < 2 ∧ 2 ≤ y.val)) := by
    rw [appended]
    unfold Fourier.selectorTerm
    congr 1
    simp [Fin.forall_fin_succ, Fourier.selectorBlock, left_block]
    tauto
  have hright : Fourier.selectorTerm (m := 2) (n := 1) false (Fin.append a ![x, x, y, y]) =
      decide ((a 0 = a 1 ∧ a 2 = a 3) ∧ (2 ≤ x.val ∧ y.val < 2)) := by
    rw [appended]
    unfold Fourier.selectorTerm
    congr 1
    simp [Fin.forall_fin_succ, Fourier.selectorBlock, left_block]
    tauto
  change (↑(Fourier.selectorEntry (m := 2) (n := 1) (Fin.append a ![x, x, y, y])) : K) = _
  unfold Fourier.selectorEntry
  rw [hleft, hright]
  have hxlt : x.val < 2 ↔ ¬ 2 ≤ x.val := Nat.not_le.symm
  have hylt : y.val < 2 ↔ ¬ 2 ≤ y.val := Nat.not_le.symm
  by_cases hx : 2 ≤ x.val <;> by_cases hy : 2 ≤ y.val <;> simp [hxlt, hylt, hx, hy]

theorem selector_sum_states {K : Type} [Semiring K] (a : Fin 4 → Fin 3) :
    (∑ x : Fin 3, ∑ y : Fin 3, (selector K).table (Fin.append a ![x, x, y, y])) =
      2 * (payload K 3).table a := by
  simp only [selector_joined_table, table_payload]
  norm_num [Fin.sum_univ_three]
  split_ifs <;> norm_num

theorem selector_sum {K : Type} [Semiring K] (a : Fin 4 → Fin 3) :
    (∑ b : Fin 2 → Fin 3, (selector K).table (Fin.append a (repeated b))) = 2 * (payload K 3).table a := by
  let e := Network.EqualitySelectorClosure.twoStates 3
  have h (x y : Fin 3) : repeated (e (x, y)) = ![x, x, y, y] := by
    funext j
    fin_cases j <;> rfl
  let term (b : Fin 2 → Fin 3) : K := (selector K).table (Fin.append a (repeated b))
  change (∑ b, term b) = _
  calc
    _ = ∑ u : Fin 3 × Fin 3, term (e u) := (Equiv.sum_comp e term).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [term, h]
      exact selector_sum_states a

include hn hi hiRoot in
theorem realizes_payload (w : Word n) (hw : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
      c.Realizes (family i P w) (fun a => scalar * (payload Qbar 3).table a) := by
  let p := family i P w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, contains, scalar, nz, cap⟩ := realizes_selector P hn hi i hiRoot w hw
  have c₁ := cap.closeEquality (n := 6) j rfl
  have c₂ := c₁.closeEquality (n := 4) j rfl
  refine ⟨(c.closeBoundaryTail 6 j.val).closeBoundaryTail 4 j.val, contains, scalar * 2,
    mul_ne_zero nz (by norm_num), c₂.congr fun a => ?_⟩
  have app (a : Fin 4 → Fin 3) (x y : Fin 3) :
      Fin.append (Fin.append a (fun _ : Fin 2 => x)) (fun _ : Fin 2 => y) =
        Fin.append a ![x, x, y, y] := by
    funext j
    fin_cases j <;> rfl
  simp only [app, ← Finset.mul_sum]
  change scalar * (∑ x : Fin 3, ∑ y : Fin 3, (selector Qbar).table (Fin.append a ![x, x, y, y])) = _
  rw [selector_sum_states, mul_assoc]

include hn hi hiRoot in
theorem family_not_vanishes (w : Word n) (hw : P.wordProblem w) : ¬(family i P w).Vanishes 0 := by
  let p := family i P w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, contains, scalar, nz, value⟩ := realizes_payload P hn hi i hiRoot w hw
  obtain ⟨legal, closeValue⟩ := value.closeLoop scalar j rfl
  intro vanish
  have hz := vanish _ legal contains
  rw [closeValue] at hz
  exact mul_ne_zero nz (by norm_num) hz

include hn hi hiRoot in
theorem family_not_finiteType (w : Word n) (hw : P.wordProblem w) : ¬(family i P w).FiniteType := by
  obtain ⟨c, _, s, nz, h⟩ := realizes_payload P hn hi i hiRoot w hw
  exact Medial.infinite_type_of_equality_loop (q := 3) (by decide) ⟨0, Nat.succ_pos _⟩ rfl nz h

end Undec.Reflection.Three
