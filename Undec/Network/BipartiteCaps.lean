module

public import Undec.Network.OpenGadget
public import Undec.Group.HNN.TwoLetterTestCode

/-! Direct capping gadgets for the two-value bipartite family. -/

@[expose] public section

namespace Undec.Network.BipartiteCaps

open Undec.Core.Holant.Source
open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval)
open Undec.TwoLetters (unsigned eval_unsigned cappingPresentation cappingString)

noncomputable section

abbrev Letter := Fin 2 × Bool

/-- The side bit records whether an edge is read at its unstarred or its starred end. -/
def dual (x : Letter) : Letter := (x.1, !x.2)

theorem dual_involutive : Function.Involutive dual := by
  rintro ⟨i, b⟩
  cases b <;> rfl

def letters (side : Bool) (bits : List (Fin 2)) : List Letter := bits.map (·, side)

def relations {k : ℕ} (rows : Fin k → List (Fin 2)) : Set (List Letter) :=
  Set.range (letters false ∘ rows)

private theorem inverseWord_letters (bits : List (Fin 2)) :
    Caps.inverseWord dual (letters false bits) = letters true bits.reverse := by
  simp [Caps.inverseWord, letters, List.map_reverse, List.map_map, Function.comp_def, dual]

private theorem wordValue_letters {k : ℕ} (rows : Fin k → List (Fin 2)) (bits : List (Fin 2)) :
    Caps.wordValue dual (relations rows) (letters false bits) =
      ((letters false bits).map PresentedGroup.of).prod := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    change PresentedGroup.mk _ (FreeGroup.mk (((b, false), true) :: _)) =
      PresentedGroup.of (b, false) * ((letters false rest).map PresentedGroup.of).prod
    rw [← ih]
    rw [Caps.wordValue, Caps.freeWord]
    exact (map_mul (PresentedGroup.mk _) (FreeGroup.of (b, false))
      (Caps.freeWord (letters false rest))).symm

/-- The doubled alphabet presents the positive bit relations with their forced duals. -/
theorem wordValue_of_positivePresentation {k : ℕ} (rows : Fin k → List (Fin 2))
    (bits : List (Fin 2))
    (h : let presentation : FP 2 k := ⟨fun i => unsigned (rows i)⟩
      eval (PresentedGroup.of (rels := presentation.relSet)) (unsigned bits) = 1) :
    Caps.wordValue dual (relations rows) (letters false bits) = 1 := by
  let presentation : FP 2 k := ⟨fun i => unsigned (rows i)⟩
  let g (b : Fin 2) : PresentedGroup (Caps.presentationRelators dual (relations rows)) :=
    PresentedGroup.of (b, false)
  have hg (l : List (Fin 2)) :
      eval g (unsigned l) = Caps.wordValue dual (relations rows) (letters false l) := by
    rw [eval_unsigned, wordValue_letters]
    simp [letters, List.map_map, Function.comp_def, g]
  have hr (i : Fin k) : eval g (presentation.relator i) = 1 := by
    change eval g (unsigned (rows i)) = 1
    rw [hg, Caps.wordValue]
    apply PresentedGroup.one_of_mem
    exact ⟨⟨letters false (rows i), Or.inl ⟨i, rfl⟩⟩, rfl⟩
  let f := SmallPresentationStatements.Conversion.presentationHom presentation g hr
  have hf := congrArg f h
  rw [map_one, SmallPresentationStatements.Conversion.presentationHom_eval, hg] at hf
  exact hf

abbrev BitPicture {k : ℕ} (rows : Fin k → List (Fin 2)) (bits : List (Fin 2)) :=
  Caps.NumberedPicture dual (Caps.orientedRelators dual (relations rows)) (letters false bits)

/-- The tile or cotile with entry one at the specified incident bit string. -/
def bitTile (K : Type) [Zero K] [One K] (bits : List (Fin 2)) : Signature K 2 where
  arity := bits.length
  table a := if List.ofFn a = bits then 1 else 0

/-- A literal bit tile on the initial ports, followed by the payload. -/
def bitSwitch {K : Type} [Zero K] {extra : ℕ} (bits : List (Fin 2))
    (payload : (Fin extra → Fin 2) → K) : Signature K 2 where
  arity := bits.length + extra
  table a := if List.ofFn (a ∘ Fin.castAdd extra) = bits then
    payload (a ∘ Fin.natAdd bits.length) else 0

/-- The marked hub reads the literal test string on the positive side. -/
theorem testString_picture {n m : ℕ} (P : FP n m)
    (hn : ∀ i, Undec.TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (Undec.TwoLetters.displayed P))
    (w : Word n) (hw : P.wordProblem w) :
    Nonempty (BitPicture (cappingString P) (Undec.TwoLetters.testString w)) := by
  apply Caps.numbered_picture_of_trivial dual dual_involutive
  apply wordValue_of_positivePresentation
  exact (Undec.TwoLetters.testString_capping P hn hi w).1 hw

namespace BitPicture

variable {k : ℕ} {rows : Fin k → List (Fin 2)} {bits : List (Fin 2)}
variable (P : BitPicture rows bits)

private abbrev PlainDart := {d : Fin P.map.dartCount // (P.letter d).2 = false}

private theorem letter_pair_side (d : Fin P.map.dartCount) :
    (P.letter (P.map.pairing d)).2 = !(P.letter d).2 :=
  congrArg Prod.snd (P.letter_pair d)

private def representative (d : Fin P.map.dartCount) : P.PlainDart :=
  if h : (P.letter d).2 = false then ⟨d, h⟩
  else ⟨P.map.pairing d, by rw [P.letter_pair_side]; cases hb : (P.letter d).2 <;> simp_all⟩

private theorem representative_plain (d : P.PlainDart) : P.representative d.val = d := by
  simp [representative, d.property]

private theorem representative_starred (d : P.PlainDart) :
    P.representative (P.map.pairing d.val) = d := by
  have hb : (P.letter (P.map.pairing d.val)).2 = true := by
    rw [P.letter_pair_side, d.property]; rfl
  apply Subtype.ext
  simp [representative, hb, P.planar.1.2.1 d.val]

private def sidedRepresentative : Fin P.map.dartCount ≃ P.PlainDart × Bool where
  toFun d := (P.representative d, (P.letter d).2)
  invFun d := if d.2 then P.map.pairing d.1.val else d.1.val
  left_inv d := by
    cases hb : (P.letter d).2 <;> simp [representative, hb, P.planar.1.2.1 d]
  right_inv := by
    rintro ⟨d, b⟩
    cases b
    · exact Prod.ext (P.representative_plain d) d.property
    · refine Prod.ext (P.representative_starred d) ?_
      change (P.letter (P.map.pairing d.val)).2 = true
      rw [P.letter_pair_side, d.property]; rfl

/-- Count the edges by their unstarred ends. -/
@[no_expose]
def edgeCount : ℕ := Fintype.card P.PlainDart

/-- The unstarred dart numbers its edge. The second coordinate is the side. -/
@[no_expose]
def dartEquiv : Fin P.map.dartCount ≃ Fin P.edgeCount × Bool :=
  P.sidedRepresentative.trans (Equiv.prodCongr (Fintype.equivFin P.PlainDart) (Equiv.refl Bool))

@[simp] theorem dartEquiv_side (d : Fin P.map.dartCount) :
    (P.dartEquiv d).2 = (P.letter d).2 := by
  unfold dartEquiv
  rfl

private theorem dartEquiv_pair (d : Fin P.map.dartCount) :
    P.dartEquiv (P.map.pairing d) = ((P.dartEquiv d).1, !(P.dartEquiv d).2) := by
  have hf (x : P.PlainDart × Bool) :
      P.map.pairing (P.sidedRepresentative.symm x) = P.sidedRepresentative.symm (x.1, !x.2) := by
    obtain ⟨e, b⟩ := x
    cases b
    · rfl
    · exact P.planar.1.2.1 e.val
  have he := congrArg P.sidedRepresentative (hf (P.sidedRepresentative d))
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at he
  exact congrArg (Equiv.prodCongr (Fintype.equivFin P.PlainDart) (Equiv.refl Bool)) he

private theorem hub_side (d : Fin P.map.dartCount) (hd : d ∈ P.hubDarts) :
    (P.letter d).2 = false := by
  have hm : P.letter d ∈ letters false bits := by
    exact (congrArg (fun word : List Letter => P.letter d ∈ word) P.hub_word).mp
      (List.mem_map_of_mem hd)
  obtain ⟨_, _, he⟩ := List.mem_map.mp hm
  exact (congrArg Prod.snd he).symm

private theorem oriented_words (row : List (Fin P.map.dartCount)) (hr : row ∈ P.internalDarts) :
    ∃ i : Fin k, (row.map P.letter = letters false (rows i)) ∨
      (row.map P.letter = letters true (rows i).reverse) := by
  rcases P.internal_words row hr with hm | hm
  · obtain ⟨i, hi⟩ := hm
    exact ⟨i, Or.inl hi.symm⟩
  · obtain ⟨word, ⟨i, rfl⟩, he⟩ := hm
    exact ⟨i, Or.inr (he.symm.trans (inverseWord_letters (rows i)))⟩

private def rowSide (row : List (Fin P.map.dartCount)) : Bool :=
  row.any fun d => (P.letter d).2

private theorem word_side {row : List (Fin P.map.dartCount)} {l : List (Fin 2)} {b : Bool}
    (h : row.map P.letter = letters b l) : ∀ d ∈ row, (P.letter d).2 = b := by
  intro d hd
  have hm : P.letter d ∈ letters b l := h ▸ List.mem_map_of_mem hd
  obtain ⟨_, _, he⟩ := List.mem_map.mp hm
  exact (congrArg Prod.snd he).symm

private theorem row_side_uniform {row : List (Fin P.map.dartCount)} (hr : row ∈ P.internalDarts) :
    ∀ d ∈ row, (P.letter d).2 = P.rowSide row := by
  obtain ⟨i, h | h⟩ := P.oriented_words row hr
  · have hs := P.word_side h
    have he : P.rowSide row = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      obtain ⟨d, hd, hb⟩ := List.any_eq_true.mp ht
      exact Bool.false_ne_true ((hs d hd).symm.trans hb)
    rw [he]
    exact hs
  · have hs := P.word_side h
    intro d hd
    have he : P.rowSide row = true := List.any_eq_true.mpr ⟨d, hd, hs d hd⟩
    exact (hs d hd).trans he.symm

/-- The internal dart rows on the selected side. -/
@[no_expose]
def sideDarts (side : Bool) : List (List (Fin P.map.dartCount)) :=
  P.internalDarts.filter fun row => if side then P.rowSide row else !P.rowSide row

/-- Replace each incident dart by its edge number. -/
def ports (row : List (Fin P.map.dartCount)) : List (Fin P.edgeCount) :=
  row.map fun d => (P.dartEquiv d).1

def code (label : List (Fin P.map.dartCount) → ℕ) : Code where
  edgeCount := P.edgeCount
  left := (P.sideDarts false).map fun row => ⟨label row, P.ports row⟩
  right := (P.sideDarts true).map fun row => ⟨label row, P.ports row⟩
  legs := P.hubDarts.reverse.map P.dartEquiv

@[simp] theorem code_legs_length (label : List (Fin P.map.dartCount) → ℕ) :
    (P.code label).legs.length = bits.length := by
  simpa [code, letters] using congrArg List.length P.hub_word

@[simp] theorem code_legs_side (label : List (Fin P.map.dartCount) → ℕ)
    (i : Fin (P.code label).legs.length) : ((P.code label).legs.get i).2 = false := by
  let j : Fin P.hubDarts.reverse.length := i.cast (List.length_map _)
  change ((P.hubDarts.reverse.map P.dartEquiv).get i).2 = false
  have he : (P.hubDarts.reverse.map P.dartEquiv).get i =
      P.dartEquiv (P.hubDarts.reverse.get j) := List.getElem_map P.dartEquiv
  rw [he, dartEquiv_side]
  exact P.hub_side _ (List.mem_reverse.mp (List.get_mem _ _))

private theorem code_sideDarts {row : List (Fin P.map.dartCount)} {side : Bool}
    (h : row ∈ P.sideDarts side) : ∀ d ∈ row, (P.dartEquiv d).2 = side := by
  have hfilter := List.mem_filter.mp h
  intro d hd
  refine (P.row_side_uniform hfilter.1 d hd).trans ?_
  revert hfilter
  cases side <;> simp

private theorem tag_ports_eq {row : List (Fin P.map.dartCount)} {side : Bool}
    (hr : row ∈ P.sideDarts side) : (P.ports row).map (Code.tagDart side) = row.map P.dartEquiv := by
  rw [ports, List.map_map]
  apply List.map_congr_left
  intro d hd
  exact Prod.ext rfl (P.code_sideDarts hr d hd).symm

private theorem code_rows_perm (label : List (Fin P.map.dartCount) → ℕ) :
    ((P.hubDarts :: P.internalDarts).map (List.map P.dartEquiv)).Perm
      ((P.code label).legs.reverse :: (P.code label).vertexDartRows) := by
  have hside : (P.sideDarts false ++ P.sideDarts true).Perm P.internalDarts := by
    have h := List.filter_append_perm (fun row => !P.rowSide row) P.internalDarts
    simpa [sideDarts] using h
  have htags (side : Bool) :
      (P.sideDarts side).map (fun row => (P.ports row).map (Code.tagDart side)) =
        (P.sideDarts side).map (List.map P.dartEquiv) :=
    List.map_congr_left fun _ hr => P.tag_ports_eq hr
  have hlegs : (P.code label).legs.reverse = P.hubDarts.map P.dartEquiv := by simp [code]
  rw [List.map_cons, hlegs]
  refine .cons _ ?_
  have hrows := hside.symm.map (List.map P.dartEquiv)
  rw [List.map_append] at hrows
  have hc : (P.code label).vertexDartRows =
      (P.sideDarts false).map (List.map P.dartEquiv) ++
        (P.sideDarts true).map (List.map P.dartEquiv) := by
    simp only [code, Code.vertexDartRows, List.map_map, Function.comp_def]
    exact congrArg₂ (· ++ ·) (htags false) (htags true)
  exact hc.symm ▸ hrows

private theorem code_vertexRows (label : List (Fin P.map.dartCount) → ℕ) :
    VertexRows (P.dartEquiv ∘ P.map.rotation ∘ P.dartEquiv.symm)
      ((P.code label).legs.reverse :: (P.code label).vertexDartRows) :=
  (P.rows.map_equiv P.dartEquiv (fun d => by simp)).perm (P.code_rows_perm label)

theorem code_wellFormed {K : Type} (palette : Palette K 2) (label : List (Fin P.map.dartCount) → ℕ)
    (hleft : ∀ row ∈ P.sideDarts false, (⟨label row, P.ports row⟩ : Row P.edgeCount).Valid palette.left)
    (hright : ∀ row ∈ P.sideDarts true,
      (⟨label row, P.ports row⟩ : Row P.edgeCount).ValidStructural palette) :
    (P.code label).WellFormed palette := by
  apply (P.code label).wellFormed_of_vertexRows (P.code_vertexRows label) false (P.code_legs_side label)
  · intro row hr
    obtain ⟨inside, hi, rfl⟩ := List.mem_map.mp hr
    exact hleft inside hi
  · intro row hr
    obtain ⟨inside, hi, rfl⟩ := List.mem_map.mp hr
    exact hright inside hi

/-- The cap code preserves the plane map and its marked exterior corner. -/
theorem code_isPlane {K : Type} {palette : Palette K 2} (label : List (Fin P.map.dartCount) → ℕ)
    (h : (P.code label).WellFormed palette) : (P.code label).IsPlane := by
  let c := P.code label
  let M := c.toMapCode h
  let hm := c.toMapCode_wellFormed h
  let e := P.dartEquiv.trans c.dartNumber
  have hrotate := (P.code_vertexRows label).rotation_eq (c.closedDartRows_vertexRows h)
  let iso : (P.map.componentPermutationSystem P.planar.1).Isomorphism
      (M.componentPermutationSystem hm) := by
    refine ⟨e, ?_, ?_⟩
    · intro d
      have he : P.dartEquiv (P.map.rotation d) = c.canonicalRotation h (P.dartEquiv d) := by
        have he := congrFun hrotate (P.dartEquiv d)
        simpa [Function.comp_def] using he
      exact (congrArg c.dartNumber he).trans (c.toMapCode_rotation h _).symm
    · intro d
      exact (congrArg c.dartNumber (P.dartEquiv_pair d)).trans (c.toMapCode_pairing h _).symm
  apply (c.isPlane_iff_toMapCode h).mpr
  apply (M.isPlanar_iff_componentEulerMeasure_eq_zero hm).mpr
  have hsource := (P.map.isPlanar_iff_componentEulerMeasure_eq_zero P.planar.1).mp P.planar
  rw [P.map.componentEulerMeasure_eq_eulerPotential_add_edgeCount P.planar.1] at hsource
  rw [M.componentEulerMeasure_eq_eulerPotential_add_edgeCount hm, ← iso.eulerPotential_eq]
  have hd : P.map.dartCount = 2 * P.edgeCount := by
    have he := Fintype.card_congr P.dartEquiv
    simp [Fintype.card_prod, Nat.mul_comm] at he
    exact he
  have he : P.map.edgeCount = M.edgeCount := by
    rw [c.toMapCode_edgeCount h]
    change P.map.dartCount / 2 = P.edgeCount
    omega
  rw [← he]
  exact hsource

section Values

open scoped BigOperators

variable {K : Type} [CommSemiring K]

private def expectedBits (row : List (Fin P.map.dartCount)) : List (Fin 2) :=
  row.map fun d => (P.letter d).1

private theorem expectedBits_relator (nonempty : ∀ i, rows i ≠ [])
    (side : Bool) (row : List (Fin P.map.dartCount)) (hr : row ∈ P.sideDarts side) :
    ∃ i : Fin k, P.expectedBits row = if side then (rows i).reverse else rows i := by
  obtain ⟨i, he | he⟩ := P.oriented_words row (List.mem_filter.mp hr).1
  · have hne : row ≠ [] := by
      intro h
      subst row
      exact nonempty i (by simpa [letters] using he.symm)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil row hne
    have hb : false = side := (P.word_side he d hd).symm.trans (P.code_sideDarts hr d hd)
    subst side
    exact ⟨i, by
      simpa [expectedBits, List.map_map, Function.comp_def, letters] using congrArg (List.map Prod.fst) he⟩
  · have hne : row ≠ [] := by
      intro h
      subst row
      exact nonempty i (by simpa [letters] using he.symm)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil row hne
    have hb : true = side := (P.word_side he d hd).symm.trans (P.code_sideDarts hr d hd)
    subst side
    exact ⟨i, by
      simpa [expectedBits, List.map_map, Function.comp_def, letters] using congrArg (List.map Prod.fst) he⟩

private def paletteSide (p : Palette K 2) (side : Bool) : List (Signature K 2) :=
  if side then p.right else p.left

private def TileLabels (p : Palette K 2) (label : List (Fin P.map.dartCount) → ℕ) : Prop :=
  ∀ (side : Bool) (row : List (Fin P.map.dartCount)), row ∈ P.sideDarts side →
    ∃ i : Fin (paletteSide p side).length,
      label row = i.val ∧ (paletteSide p side).get i = bitTile K (P.expectedBits row)

private theorem sideDarts_rowSide (row : List (Fin P.map.dartCount)) (hr : row ∈ P.internalDarts) :
    row ∈ P.sideDarts (P.rowSide row) := by
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  cases hs : P.rowSide row <;> rfl

private theorem rowSide_eq_of_mem_sideDarts {row : List (Fin P.map.dartCount)} {side : Bool}
    (hr : row ∈ P.sideDarts side) : P.rowSide row = side := by
  have hfilter := (List.mem_filter.mp hr).2
  revert hfilter
  cases side <;> simp

private theorem exists_tileLabels (p : Palette K 2) (nonempty : ∀ i, rows i ≠ [])
    (hl : ∀ i, bitTile K (rows i) ∈ p.left)
    (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right) :
    ∃ label, P.TileLabels p label := by
  classical
  have h (row : List (Fin P.map.dartCount)) (hrow : row ∈ P.internalDarts) :
      ∃ i : Fin (paletteSide p (P.rowSide row)).length,
        (paletteSide p (P.rowSide row)).get i = bitTile K (P.expectedBits row) := by
    obtain ⟨j, hj⟩ := P.expectedBits_relator nonempty _ row (P.sideDarts_rowSide row hrow)
    apply List.mem_iff_get.mp
    rw [hj]
    cases P.rowSide row
    · exact hl j
    · exact hr j
  refine ⟨fun row => if hrow : row ∈ P.internalDarts then (h row hrow).choose.val else 0, ?_⟩
  intro side row hrow
  obtain rfl := P.rowSide_eq_of_mem_sideDarts hrow
  have hi := (List.mem_filter.mp hrow).1
  exact ⟨(h row hi).choose, dite_eq_left hi, (h row hi).choose_spec⟩

private def bitState (edge : Fin P.edgeCount) : Fin 2 :=
  (P.letter ((Fintype.equivFin P.PlainDart).symm edge).val).1

private theorem bitState_dart (d : Fin P.map.dartCount) :
    P.bitState (P.dartEquiv d).1 = (P.letter d).1 := by
  change (P.letter ((Fintype.equivFin P.PlainDart).symm
    ((Fintype.equivFin P.PlainDart) (P.representative d))).val).1 = _
  rw [Equiv.symm_apply_apply]
  unfold representative
  split
  · rfl
  · have he := congrArg Prod.fst (P.letter_pair d)
    exact he

private theorem starred_row (edge : Fin P.edgeCount) :
    ∃ row ∈ P.sideDarts true, ∃ d ∈ row, (P.dartEquiv d).1 = edge := by
  let d := P.dartEquiv.symm (edge, true)
  have he : P.dartEquiv d = (edge, true) := P.dartEquiv.apply_symm_apply _
  have hb : (P.letter d).2 = true := congrArg Prod.snd he
  have hn : d ∉ P.hubDarts := fun hd => Bool.false_ne_true ((P.hub_side d hd).symm.trans hb)
  have hm := P.rows.covers d
  rw [List.flatten_cons, List.mem_append] at hm
  obtain ⟨row, hr, hd⟩ := List.mem_flatten.mp (hm.resolve_left hn)
  refine ⟨row, List.mem_filter.mpr ⟨hr, ?_⟩, d, hd, congrArg Prod.fst he⟩
  exact List.any_eq_true.mpr ⟨d, hd, hb⟩

variable (p : Palette K 2) (label : List (Fin P.map.dartCount) → ℕ)

private theorem code_tiles_wellFormed (hlabels : P.TileLabels p label) : (P.code label).WellFormed p := by
  apply P.code_wellFormed p label
  · intro row hr
    obtain ⟨i, hi, htile⟩ := hlabels false row hr
    let j : Fin p.left.length := ⟨label row, hi ▸ i.isLt⟩
    refine ⟨j.isLt, ?_⟩
    change p.left.get i = _ at htile
    change (P.ports row).length = (p.left.get j).arity
    have hj : j = i := Fin.ext hi
    rw [hj, htile]
    simp [ports, bitTile, expectedBits]
  · intro row hr
    obtain ⟨i, hi, htile⟩ := hlabels true row hr
    let j : Fin p.right.length := ⟨label row, hi ▸ i.isLt⟩
    refine Or.inl ⟨j.isLt, ?_⟩
    change p.right.get i = _ at htile
    change (P.ports row).length = (p.right.get j).arity
    have hj : j = i := Fin.ext hi
    rw [hj, htile]
    simp [ports, bitTile, expectedBits]

private theorem rowValue_tile (hlabels : P.TileLabels p label)
    (side : Bool) (row : List (Fin P.map.dartCount))
    (hr : row ∈ P.sideDarts side) (a : Fin P.edgeCount → Fin 2) :
    rowValue (paletteSide p side) a ⟨label row, P.ports row⟩ =
      if ∀ d ∈ row, a (P.dartEquiv d).1 = (P.letter d).1 then 1 else 0 := by
  obtain ⟨i, hi, htile⟩ := hlabels side row hr
  have hports : (P.ports row).length = (P.expectedBits row).length := by
    simp [ports, expectedBits]
  have hf : List.ofFn (fun j : Fin (P.expectedBits row).length =>
      a ((P.ports row).get (j.cast hports.symm))) = (P.ports row).map a := by
    apply List.ext_getElem (by simp [hports])
    intro j hj hj'
    simp
  have hrow := Code.rowValue_of_signature (P.code label) (paletteSide p side)
    ⟨label row, P.ports row⟩ a i hi htile hports
  refine hrow.trans ?_
  change (if List.ofFn (fun j : Fin (P.expectedBits row).length =>
    a ((P.ports row).get (j.cast hports.symm))) = P.expectedBits row then 1 else 0) = _
  rw [hf]
  simp only [ports, List.map_map, Function.comp_def, expectedBits, List.map_inj_left]

private theorem code_weight (hlabels : P.TileLabels p label)
    (hfinite : p.equalities = false) (a : Fin P.edgeCount → Fin 2) :
    (P.code label).weight p a = if a = P.bitState then 1 else 0 := by
  classical
  let leftFactor row := rowValue p.left a ⟨label row, P.ports row⟩
  let rightFactor row := rowValue p.right a ⟨label row, P.ports row⟩
  have hweight : (P.code label).weight p a =
      ((P.sideDarts false).map leftFactor).prod * ((P.sideDarts true).map rightFactor).prod := by
    have hright : structuralValue p a = rowValue p.right a :=
      funext fun row => by simp [structuralValue, hfinite]
    simp [Code.weight, code, hright, List.map_map, Function.comp_def, leftFactor, rightFactor]
  rw [hweight]
  by_cases ha : a = P.bitState
  · rw [ite_eq_left ha]
    have h₁ : ∀ row ∈ P.sideDarts false, leftFactor row = 1 := by
      intro row hr
      exact (P.rowValue_tile p label hlabels false row hr a).trans
        (ite_eq_left fun d _ => (congrFun ha _).trans (P.bitState_dart d))
    have h₂ : ∀ row ∈ P.sideDarts true, rightFactor row = 1 := by
      intro row hr
      exact (P.rowValue_tile p label hlabels true row hr a).trans
        (ite_eq_left fun d _ => (congrFun ha _).trans (P.bitState_dart d))
    rw [List.prod_eq_one (fun x hx => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact h₁ row hr), List.prod_eq_one (fun x hx => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      exact h₂ row hr), one_mul]
  · have hne : ∃ e, a e ≠ P.bitState e := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨e, he⟩ := hne
    obtain ⟨row, hr, d, hd, hde⟩ := P.starred_row e
    have hm : (0 : K) ∈ (P.sideDarts true).map rightFactor := by
      refine List.mem_map.mpr ⟨row, hr, (P.rowValue_tile p label hlabels true row hr a).trans
        (ite_eq_right fun h => ?_)⟩
      exact he (hde ▸ ((h d hd).trans (P.bitState_dart d).symm))
    rw [ite_eq_right ha, List.prod_eq_zero hm, mul_zero]

private theorem code_value (hlabels : P.TileLabels p label) (hfinite : p.equalities = false)
    (x : Fin (P.code label).legs.length → Fin 2) :
    gadgetValue p (P.code label) x =
      if x = (P.code label).readBoundary P.bitState then 1 else 0 := by
  classical
  let c := P.code label
  let state : Fin c.edgeCount → Fin 2 := P.bitState
  let term (a : Fin c.edgeCount → Fin 2) := if ∀ i, a (c.legs.get i).1 = x i then c.weight p a else 0
  change (∑ a, term a) = if x = c.readBoundary state then 1 else 0
  calc
    _ = term state := by
      apply Finset.sum_eq_single state
      · intro a _ ha
        have hw : c.weight p a = 0 := (P.code_weight p label hlabels hfinite a).trans (ite_eq_right ha)
        simp [term, hw]
      · simp
    _ = _ := by
      have he : (∀ i, state (c.legs.get i).1 = x i) ↔ x = c.readBoundary state :=
        ⟨fun h => (funext h).symm, fun h i => (congrFun h i).symm⟩
      have hstate : c.weight p state = 1 :=
        (P.code_weight p label hlabels hfinite state).trans (ite_eq_left rfl)
      simp only [term, he, hstate]

private theorem bitState_boundary : (List.ofFn ((P.code label).readBoundary P.bitState)).reverse = bits := by
  let c := P.code label
  have hread : List.ofFn (c.readBoundary P.bitState) = c.legs.map (fun d => P.bitState d.1) :=
    List.ofFn_getElem_eq_map c.legs (fun d => P.bitState d.1)
  calc
    _ = (c.legs.map (fun leg => P.bitState leg.1)).reverse := congrArg List.reverse hread
    _ = P.expectedBits P.hubDarts := by
      change ((P.hubDarts.reverse.map P.dartEquiv).map (fun leg => P.bitState leg.1)).reverse = _
      simp only [List.map_map, Function.comp_def, bitState_dart, List.map_reverse, List.reverse_reverse,
        expectedBits]
    _ = _ := by
      simpa [expectedBits, letters, List.map_map, Function.comp_def] using
        congrArg (List.map Prod.fst) P.hub_word

private theorem hub_value {extra : ℕ} (payload : (Fin extra → Fin 2) → K)
    (hub : Fin p.left.length) (hSwitch : p.left.get hub = bitSwitch bits payload)
    (a : Fin (P.code label).edgeCount → Fin 2) (b : Fin extra → Fin 2) :
    let c := P.code label
    rowValue p.left ((c.attachedAssignment extra).symm (a, b)) (c.hubRow extra hub.val) =
      if (List.ofFn (c.readBoundary a)).reverse = bits then payload b else 0 := by
  let c := P.code label
  let state := (c.attachedAssignment extra).symm (a, b)
  let hports := (c.hubRow_ports_length extra hub.val).trans
    (congrArg (· + extra) (P.code_legs_length label))
  let seen (i : Fin (bits.length + extra)) :=
    state ((c.hubRow extra hub.val).ports.get (i.cast hports.symm))
  have hcat : List.ofFn (seen ∘ Fin.castAdd extra) ++ List.ofFn (seen ∘ Fin.natAdd bits.length) =
      (List.ofFn (c.readBoundary a)).reverse ++ List.ofFn b :=
    List.ofFn_add.symm.trans (c.hubRow_input_words (P.code_legs_length label) extra hub.val a b)
  have hp := List.append_inj hcat (by simp [c, P.code_legs_length label])
  have htail : seen ∘ Fin.natAdd bits.length = b := List.ofFn_injective hp.2
  have hrow := Code.rowValue_of_signature (c.attachAtConstraintBoundary extra hub.val)
    p.left (c.hubRow extra hub.val) state hub rfl hSwitch hports
  refine hrow.trans ?_
  change (if List.ofFn (seen ∘ Fin.castAdd extra) = bits then
    payload (seen ∘ Fin.natAdd bits.length) else 0) = _
  rw [hp.1, htail]

include P in
/-- Attach the switch at the marked corner and retain precisely its payload tensor. -/
theorem attached_realizes_at_hub {extra : ℕ} (nonempty : ∀ i, rows i ≠ [])
    (hfinite : p.equalities = false) (hl : ∀ i, bitTile K (rows i) ∈ p.left)
    (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right) (payload : (Fin extra → Fin 2) → K)
    (hub : Fin p.left.length) (hSwitch : p.left.get hub = bitSwitch bits payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧
      (∃ r ∈ c.left, r.label = hub.val ∧ ∀ i : Fin c.legs.length, (c.legs.get i).1 ∈ r.ports) ∧
      (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  classical
  obtain ⟨labels, hlabels⟩ := P.exists_tileLabels p nonempty hl hr
  let c := P.code labels
  let t := c.attachAtConstraintBoundary extra hub.val
  have hc := P.code_tiles_wellFormed p labels hlabels
  let width := c.attachAtConstraintBoundary_legs_length extra hub.val
  have hvalid : (c.hubRow extra hub.val).Valid p.left := by
    refine ⟨hub.isLt, ?_⟩
    change (c.hubRow extra hub.val).ports.length = (p.left.get hub).arity
    exact (c.hubRow_ports_length extra hub.val).trans
      ((congrArg (· + extra) (P.code_legs_length labels)).trans (congrArg Signature.arity hSwitch).symm)
  have hside := P.code_legs_side labels
  refine ⟨t, width, c.attachAtConstraintBoundary_wellFormed hc hside extra hub.val hvalid,
    c.attachAtConstraintBoundary_isPlane hc (P.code_isPlane labels hc) hside extra hub.val hvalid,
    ⟨c.hubRow extra hub.val, List.mem_cons_self, rfl, fun i => ?_⟩,
    fun i => congrArg Prod.snd (c.attachAtConstraintBoundary_legs_get extra hub.val i), ?_⟩
  · exact c.attachAtConstraintBoundary_legs_at_hub extra hub.val i
  intro x
  let H (input : Fin c.legs.length → Fin 2) (output : Fin extra → Fin 2) : K :=
    if (List.ofFn input).reverse = bits then payload output else 0
  calc
    _ = ∑ y : Fin c.legs.length → Fin 2,
        gadgetValue p c y * H y (x ∘ (finCongr width).symm) :=
      c.attachAtConstraintBoundary_value extra hub.val p H (P.hub_value p labels payload hub hSwitch) x
    _ = _ := by
      let input : Fin c.legs.length → Fin 2 := c.readBoundary P.bitState
      rw [Finset.sum_eq_single input]
      · have hv : gadgetValue p c input = 1 :=
          (P.code_value p labels hlabels hfinite input).trans (ite_eq_left rfl)
        rw [hv, one_mul]
        exact ite_eq_left (P.bitState_boundary labels)
      · intro y _ hy
        have hv : gadgetValue p c y = 0 :=
          (P.code_value p labels hlabels hfinite y).trans (ite_eq_right hy)
        rw [hv, zero_mul]
      · simp

include P in
/-- The exact payload realization, retaining the marked switch label. -/
theorem attached_realizes_with_hub {extra : ℕ} (nonempty : ∀ i, rows i ≠ [])
    (hfinite : p.equalities = false) (hl : ∀ i, bitTile K (rows i) ∈ p.left)
    (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right) (payload : (Fin extra → Fin 2) → K)
    (hub : Fin p.left.length) (hSwitch : p.left.get hub = bitSwitch bits payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧ c.Contains hub.val ∧ (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨c, width, h, hp, ⟨r, hr', label, _⟩, hs, hv⟩ :=
    P.attached_realizes_at_hub p nonempty hfinite hl hr payload hub hSwitch
  exact ⟨c, width, h, hp, ⟨r, hr', label⟩, hs, hv⟩

include P in
/-- The exact payload realization with its structural exposed ends. -/
theorem attached_realizes {extra : ℕ} (nonempty : ∀ i, rows i ≠ [])
    (hfinite : p.equalities = false) (hl : ∀ i, bitTile K (rows i) ∈ p.left)
    (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right) (payload : (Fin extra → Fin 2) → K)
    (hub : Fin p.left.length) (hSwitch : p.left.get hub = bitSwitch bits payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧ (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨c, width, h, hp, _, hs, hv⟩ := P.attached_realizes_with_hub p nonempty hfinite hl hr payload hub hSwitch
  exact ⟨c, width, h, hp, hs, hv⟩

end Values

end BitPicture

/-- A trivial positive word can be capped with every exposed leg at its switch vertex. -/
theorem cap_string_at_hub {K : Type} [CommSemiring K] {k extra : ℕ} (rows : Fin k → List (Fin 2))
    (bits : List (Fin 2)) (nonempty : ∀ i, rows i ≠ [])
    (trivial : let presentation : FP 2 k := ⟨fun i => unsigned (rows i)⟩
      eval (PresentedGroup.of (rels := presentation.relSet)) (unsigned bits) = 1)
    (p : Palette K 2) (hfinite : p.equalities = false)
    (hl : ∀ i, bitTile K (rows i) ∈ p.left) (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right)
    (payload : (Fin extra → Fin 2) → K) (hub : Fin p.left.length)
    (hSwitch : p.left.get hub = bitSwitch bits payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧
      (∃ r ∈ c.left, r.label = hub.val ∧ ∀ i : Fin c.legs.length, (c.legs.get i).1 ∈ r.ports) ∧
      (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
      ∀ x : Fin c.legs.length → Fin 2,
        gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨P⟩ := Caps.numbered_picture_of_trivial dual dual_involutive (relations rows) (letters false bits)
    (wordValue_of_positivePresentation rows bits trivial)
  exact BitPicture.attached_realizes_at_hub P p nonempty hfinite hl hr payload hub hSwitch

/-- The direct plane cap for a positive presentation uses the relator tiles, reversed
cotiles, and one copy of the switch. -/
theorem cap_string {K : Type} [CommSemiring K] {k extra : ℕ} (rows : Fin k → List (Fin 2))
    (bits : List (Fin 2)) (nonempty : ∀ i, rows i ≠ [])
    (trivial : let presentation : FP 2 k := ⟨fun i => unsigned (rows i)⟩
      eval (PresentedGroup.of (rels := presentation.relSet)) (unsigned bits) = 1)
    (p : Palette K 2) (hfinite : p.equalities = false)
    (hl : ∀ i, bitTile K (rows i) ∈ p.left) (hr : ∀ i, bitTile K (rows i).reverse ∈ p.right)
    (payload : (Fin extra → Fin 2) → K) (hub : Fin p.left.length)
    (hSwitch : p.left.get hub = bitSwitch bits payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧ (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨c, width, well, plane, _, side, value⟩ :=
    cap_string_at_hub rows bits nonempty trivial p hfinite hl hr payload hub hSwitch
  exact ⟨c, width, well, plane, side, value⟩

/-- The exact plane cap keeps an occurrence of the switch at its marked hub. -/
theorem testString_realizes_with_hub {K : Type} [CommSemiring K] {n m extra : ℕ} (P : FP n m)
    (hn : ∀ i, Undec.TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (Undec.TwoLetters.displayed P))
    (w : Word n) (hw : P.wordProblem w) (p : Palette K 2) (hfinite : p.equalities = false)
    (hl : ∀ i, bitTile K (cappingString P i) ∈ p.left)
    (hr : ∀ i, bitTile K (cappingString P i).reverse ∈ p.right)
    (payload : (Fin extra → Fin 2) → K) (hub : Fin p.left.length)
    (hSwitch : p.left.get hub = bitSwitch (Undec.TwoLetters.testString w) payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧ c.Contains hub.val ∧ (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨picture⟩ := testString_picture P hn hi w hw
  exact picture.attached_realizes_with_hub p (Undec.TwoLetters.cappingString_ne_nil P) hfinite hl hr payload hub hSwitch

/-- The two-letter test string admits an exact plane cap when the base word is trivial. -/
theorem testString_realizes {K : Type} [CommSemiring K] {n m extra : ℕ} (P : FP n m)
    (hn : ∀ i, Undec.TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (Undec.TwoLetters.displayed P))
    (w : Word n) (hw : P.wordProblem w) (p : Palette K 2) (hfinite : p.equalities = false)
    (hl : ∀ i, bitTile K (cappingString P i) ∈ p.left)
    (hr : ∀ i, bitTile K (cappingString P i).reverse ∈ p.right)
    (payload : (Fin extra → Fin 2) → K) (hub : Fin p.left.length)
    (hSwitch : p.left.get hub = bitSwitch (Undec.TwoLetters.testString w) payload) :
    ∃ c : Code, ∃ width : c.legs.length = extra,
      c.WellFormed p ∧ c.IsPlane ∧ (∀ i : Fin c.legs.length, (c.legs.get i).2 = true) ∧
        ∀ x : Fin c.legs.length → Fin 2,
          gadgetValue p c x = payload (x ∘ (finCongr width).symm) := by
  obtain ⟨c, width, legal, plane, _, side, value⟩ :=
    testString_realizes_with_hub P hn hi w hw p hfinite hl hr payload hub hSwitch
  exact ⟨c, width, legal, plane, side, value⟩

end

end Undec.Network.BipartiteCaps
