module

public import Undec.Network.CapAttachment
public import Undec.Core.Holant.Bridge.GadgetSubstitutionFamily

/-! Open network codes as the core's palette-certified gadgets. -/

@[expose] public section

namespace Undec.Code

open Undec.Core.Holant
open Undec.Core.Holant.Diagram
open Undec.Network (VertexRows)

noncomputable section

variable (c : Code)

/-- List the constraint rows first and tag each row with its side. -/
def taggedRows : List (Bool × Row c.edgeCount) :=
  (c.left.map fun r => (false, r)) ++ (c.right.map fun r => (true, r))

private def rowDarts {n : ℕ} (entry : Bool × Row n) : List (Fin n × Bool) :=
  entry.2.ports.map fun edge => (edge, entry.1)

private theorem vertexDartRows_eq_tagged : c.vertexDartRows = c.taggedRows.map rowDarts := by
  simp only [vertexDartRows, taggedRows, List.map_append, List.map_map, rowDarts, Function.comp_def]
  rfl

abbrev OpenVertex := Fin c.taggedRows.length

def openArity (v : c.OpenVertex) : ℕ := (c.taggedRows.get v).2.ports.length

abbrev OpenSlot := (Σ v : c.OpenVertex, Fin (c.openArity v)) ⊕ Fin c.legs.length

def openSlotDart : c.OpenSlot → Dart c
  | .inl ⟨v, p⟩ => ((c.taggedRows.get v).2.ports.get p.rev, (c.taggedRows.get v).1)
  | .inr p => c.legs.get p

private theorem openSlotDart_mem_row (v : c.OpenVertex) (p : Fin (c.openArity v)) :
    c.openSlotDart (.inl ⟨v, p⟩) ∈ rowDarts (c.taggedRows.get v) :=
  List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

private theorem openSlotDart_bijective {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) : Function.Bijective c.openSlotDart := by
  have hrows := c.closedDartRows_vertexRows h
  rw [c.vertexDartRows_eq_tagged] at hrows
  have hsep : c.legs.reverse.Disjoint (c.taggedRows.map rowDarts).flatten :=
    List.disjoint_of_nodup_append hrows.nodup
  have hnd := List.nodup_flatten.mp hrows.nodup
  have hrowSep : c.taggedRows.Pairwise (fun a b => (rowDarts a).Disjoint (rowDarts b)) :=
    List.pairwise_map.mp hnd.2.tail
  have hport (v : c.OpenVertex) (j : Fin (c.openArity v)) :
      c.openSlotDart (.inl ⟨v, j⟩) ∈ (c.taggedRows.map rowDarts).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.get_mem _ v, rfl⟩, c.openSlotDart_mem_row v j⟩
  have hleg (i : Fin c.legs.length) : c.openSlotDart (.inr i) ∈ c.legs.reverse :=
    List.mem_reverse.mpr (List.get_mem _ _)
  constructor
  · intro x y heq
    rcases x with ⟨v, i⟩ | b <;> rcases y with ⟨w, j⟩ | d
    · have hv : v = w := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hh | hh
        · exact (hrowSep.rel_get_of_lt hh) (c.openSlotDart_mem_row v i)
            (heq.symm ▸ c.openSlotDart_mem_row w j)
        · exact (hrowSep.rel_get_of_lt hh) (c.openSlotDart_mem_row w j)
            (heq ▸ c.openSlotDart_mem_row v i)
      subst w
      have hnr := hnd.1 (rowDarts (c.taggedRows.get v))
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.get_mem _ v, rfl⟩))
      have hnp := List.Nodup.of_map _ hnr
      have hp : i = j := Fin.rev_injective (hnp.injective_get (congrArg Prod.fst heq))
      subst j
      rfl
    · exact (hsep (hleg d) (heq ▸ hport v i)).elim
    · exact (hsep (hleg b) (heq.symm ▸ hport w j)).elim
    · have hn := List.nodup_reverse.mp (hnd.1 _ List.mem_cons_self)
      exact congrArg Sum.inr (hn.injective_get heq)
  · intro dart
    have hm := hrows.covers dart
    rcases List.mem_append.mp hm with hb | hv
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hb)
      exact ⟨.inr i, hi⟩
    · obtain ⟨ports, hp, hd⟩ := List.mem_flatten.mp hv
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨v, rfl⟩ := List.mem_iff_get.mp he
      obtain ⟨edge, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      refine ⟨.inl ⟨v, j.rev⟩, ?_⟩
      change ((c.taggedRows.get v).2.ports.get j.rev.rev, (c.taggedRows.get v).1) = _
      rw [Fin.rev_rev]

/-- Number each slot by its corresponding dart, retaining the boundary order. -/
def openSlotEquiv {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    c.OpenSlot ≃ Fin (c.edgeCount * 2) :=
  (Equiv.ofBijective c.openSlotDart (by exact c.openSlotDart_bijective h)).trans c.dartNumber

/-- The open shape uses the code's boundary list and reverses each
internal port table for the core's predecessor convention. -/
def labelledOpen {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    LabelledCode (fun _ => Bool × ℕ) where
  shape := {
    flagCount := c.edgeCount * 2
    vertexCount := c.taggedRows.length
    boundaryCount := c.legs.length
    attach := fun flag => (c.openSlotEquiv h).symm flag |>.map Sigma.fst id
    pairing := c.dartNumber.permCongr (flipPerm c)
    arity := c.openArity
    portFlag := fun v p => c.openSlotEquiv h (.inl ⟨v, p⟩)
    boundaryFlag := fun i => c.openSlotEquiv h (.inr i)
    circles := 0
  }
  signatureCode := fun v => ((c.taggedRows.get v).1, (c.taggedRows.get v).2.label)

theorem labelledOpen_circles {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    (c.labelledOpen h).shape.circles = 0 := rfl

theorem labelledOpen_boundaryCount {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    (c.labelledOpen h).shape.boundaryCount = c.legs.length := rfl

private theorem labelledOpen_pairing {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p)
    (dart : Dart c) :
    (c.labelledOpen h).shape.pairing (c.dartNumber dart) = c.dartNumber (flipPerm c dart) := by
  change c.dartNumber (flipPerm c (c.dartNumber.symm (c.dartNumber dart))) = _
  rw [Equiv.symm_apply_apply]

theorem labelledOpen_wellFormed {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p) :
    (c.labelledOpen h).shape.WellFormed := by
  let e := c.openSlotEquiv h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨dart, rfl⟩ := c.dartNumber.surjective f
    rw [c.labelledOpen_pairing, c.labelledOpen_pairing]
    rcases dart with ⟨edge, bit⟩
    cases bit <;> rfl
  · intro f hf
    obtain ⟨dart, rfl⟩ := c.dartNumber.surjective f
    rw [c.labelledOpen_pairing] at hf
    have heq := congrArg Prod.snd (c.dartNumber.injective hf)
    rcases dart with ⟨edge, bit⟩
    cases bit <;> cases heq
  · intro v p
    change Sum.map Sigma.fst id (e.symm (e (.inl ⟨v, p⟩))) = .inl v
    rw [Equiv.symm_apply_apply]
    rfl
  · intro v a b hab
    have he := Sum.inl.inj (e.injective hab)
    apply Fin.ext
    exact congrArg (fun vp : Σ v : c.OpenVertex, Fin (c.openArity v) => vp.2.val) he
  · intro v flag hv
    change c.OpenVertex at v
    obtain ⟨⟨w, j⟩ | i, rfl⟩ := e.surjective flag
    · change Sum.map Sigma.fst id (e.symm (e (.inl ⟨w, j⟩))) = .inl v at hv
      rw [Equiv.symm_apply_apply] at hv
      have h : w = v := Sum.inl.inj hv
      subst w
      exact ⟨j, rfl⟩
    · change Sum.map Sigma.fst id (e.symm (e (.inr i))) = .inl v at hv
      rw [Equiv.symm_apply_apply] at hv
      cases hv
  · intro i
    change Sum.map Sigma.fst id (e.symm (e (.inr i))) = .inr i
    rw [Equiv.symm_apply_apply]
    rfl
  · intro i flag hi
    change Fin c.legs.length at i
    obtain ⟨⟨v, j⟩ | k, rfl⟩ := e.surjective flag
    · change Sum.map Sigma.fst id (e.symm (e (.inl ⟨v, j⟩))) = .inr i at hi
      rw [Equiv.symm_apply_apply] at hi
      cases hi
    · change Sum.map Sigma.fst id (e.symm (e (.inr k))) = .inr i at hi
      rw [Equiv.symm_apply_apply] at hi
      have heq : k = i := Sum.inr.inj hi
      subst k
      rfl

private theorem taggedRow_side (v : c.OpenVertex) :
    ((c.taggedRows.get v).1 = false ∧ (c.taggedRows.get v).2 ∈ c.left) ∨
      ((c.taggedRows.get v).1 = true ∧ (c.taggedRows.get v).2 ∈ c.right) := by
  have hm : c.taggedRows.get v ∈ c.taggedRows := List.get_mem _ _
  rcases List.mem_append.mp hm with hleft | hright
  · obtain ⟨row, hrow, hr⟩ := List.mem_map.mp hleft
    exact Or.inl ⟨(congrArg Prod.fst hr).symm, (congrArg Prod.snd hr) ▸ hrow⟩
  · obtain ⟨row, hrow, hr⟩ := List.mem_map.mp hright
    exact Or.inr ⟨(congrArg Prod.fst hr).symm, (congrArg Prod.snd hr) ▸ hrow⟩

private theorem cyclicNext_eq_get_rotate {V : Type} (l : List V) (i : Fin l.length) :
    cyclicNext l i = l.get (finRotate l.length i) := by
  unfold cyclicNext
  apply congrArg l.get
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def]

private theorem rev_predecessor {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).rev = finRotate n i.rev := by
  have h := DFunLike.congr_fun (Source.Permutation.revPerm_mul_finRotate_mul_revPerm n) i
  have hv : (finRotate n i.rev).rev = (finRotate n).symm i := h
  simpa only [Fin.rev_rev] using (congrArg Fin.rev hv).symm

private theorem openSlotDart_rotate_port {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (v : c.OpenVertex) (i : Fin (c.openArity v)) :
    c.canonicalRotation h (c.openSlotDart (.inl ⟨v, i⟩)) =
      c.openSlotDart (.inl ⟨v, (finRotate (c.openArity v)).symm i⟩) := by
  let entry := c.taggedRows.get v
  let row := entry.2
  let j : Fin row.ports.length := i
  change c.canonicalRotation h (row.ports.get j.rev, entry.1) =
    (row.ports.get ((finRotate row.ports.length).symm j).rev, entry.1)
  rw [rev_predecessor, ← cyclicNext_eq_get_rotate]
  rcases c.taggedRow_side v with ⟨hside, hrow⟩ | ⟨hside, hrow⟩
  · have hf : entry.1 = false := hside
    rw [hf]
    exact (c.canonicalRotation_matches h).1 row hrow j.rev
  · have ht : entry.1 = true := hside
    rw [ht]
    exact (c.canonicalRotation_matches h).2.1 row hrow j.rev

private theorem openSlotDart_rotate_boundary {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (i : Fin c.legs.length) :
    c.canonicalRotation h (c.openSlotDart (.inr i)) =
      c.openSlotDart (.inr ((finRotate c.legs.length).symm i)) := by
  let prior := (finRotate c.legs.length).symm i
  have ht := (c.canonicalRotation_matches h).2.2 prior
  rw [cyclicNext_eq_get_rotate, (finRotate c.legs.length).apply_symm_apply i] at ht
  exact ht

private theorem labelledOpen_canonicalRotation {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (flag : Fin (c.edgeCount * 2)) :
    Source.canonicalRotation (c.labelledOpen h).shape (c.labelledOpen_wellFormed h) flag =
      (c.toMapCode h).rotation flag := by
  obtain ⟨slot, rfl⟩ := (c.openSlotEquiv h).surjective flag
  rcases slot with ⟨v, i⟩ | j
  · have hf : Source.canonicalRotation (c.labelledOpen h).shape (c.labelledOpen_wellFormed h)
        (c.dartNumber (c.openSlotDart (.inl ⟨v, i⟩))) =
      c.dartNumber (c.openSlotDart (.inl ⟨v, (finRotate (c.openArity v)).symm i⟩)) :=
        Source.canonicalRotation_port (c.labelledOpen h).shape (c.labelledOpen_wellFormed h) v i
    exact hf.trans ((congrArg c.dartNumber (c.openSlotDart_rotate_port h v i).symm).trans
      (c.toMapCode_rotation h _).symm)
  · have hf : Source.canonicalRotation (c.labelledOpen h).shape (c.labelledOpen_wellFormed h)
        (c.dartNumber (c.openSlotDart (.inr j))) =
      c.dartNumber (c.openSlotDart (.inr ((finRotate c.legs.length).symm j))) :=
        Source.canonicalRotation_boundary (c.labelledOpen h).shape (c.labelledOpen_wellFormed h) j
    exact hf.trans ((congrArg c.dartNumber (c.openSlotDart_rotate_boundary h j).symm).trans
      (c.toMapCode_rotation h _).symm)

theorem labelledOpen_planar {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (hp : c.IsPlane) :
    (Source.canonicalMap (c.labelledOpen h).shape (c.labelledOpen_wellFormed h)).IsPlanar := by
  have hm : Source.canonicalMap (c.labelledOpen h).shape (c.labelledOpen_wellFormed h) =
      c.toMapCode h := by
    unfold Source.canonicalMap Source.canonicalEmbeddedShapeCode Source.EmbeddedShapeCode.toMapCode
    change { dartCount := c.edgeCount * 2
             rotation := Source.canonicalRotation (c.labelledOpen h).shape (c.labelledOpen_wellFormed h)
             pairing := (c.toMapCode h).pairing } = c.toMapCode h
    exact congrArg (fun rotate : Fin (c.edgeCount * 2) → Fin (c.edgeCount * 2) =>
      (⟨c.edgeCount * 2, rotate, (c.toMapCode h).pairing⟩ : Source.MapCode))
        (funext (c.labelledOpen_canonicalRotation h))
  rw [hm]
  exact (c.isPlane_iff_toMapCode h).mp hp

private theorem paletteLabelValid_of_row {K : Type} {q : ℕ}
    (p : Palette K q) (row : Row c.edgeCount) (side : Bool)
    (hv : row.Valid (if side then p.right else p.left)) :
    Bridge.PaletteLabelValid p.toHolant row.ports.length (side, row.label) := by
  obtain ⟨hlabel, harity⟩ := hv
  have hside : Bridge.paletteSide p.toHolant side =
      (if side then p.right else p.left).map Signature.toHolant := by
    cases side <;> rfl
  change ∃ i : Fin (Bridge.paletteSide p.toHolant side).length, i.val = row.label ∧
    ((Bridge.paletteSide p.toHolant side).get i).arity = row.ports.length
  rw [hside]
  have hindex := List.length_map (f := Signature.toHolant (K := K) (d := q))
    (as := if side then p.right else p.left)
  refine ⟨⟨row.label, hindex.symm ▸ hlabel⟩, rfl, ?_⟩
  have hget : ((if side then p.right else p.left).map Signature.toHolant).get
        ⟨row.label, hindex.symm ▸ hlabel⟩ =
      ((if side then p.right else p.left).get ⟨row.label, hlabel⟩).toHolant :=
    List.getElem_map _
  rw [hget]
  exact harity.symm

theorem labelledOpen_palettePlaneCode {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (hp : c.IsPlane) (hfinite : p.equalities = false) :
    Bridge.PalettePlaneCode p.toHolant (c.labelledOpen h) := by
  refine ⟨c.labelledOpen_wellFormed h, c.labelledOpen_planar h hp, ⟨?_, ?_⟩⟩
  · intro vertex
    let row := (c.taggedRows.get vertex).2
    let side := (c.taggedRows.get vertex).1
    change Bridge.PaletteLabelValid p.toHolant row.ports.length (side, row.label)
    apply c.paletteLabelValid_of_row
    rcases c.taggedRow_side vertex with ⟨hside, hr⟩ | ⟨hside, hr⟩
    · rw [show side = false from hside]
      exact h.1 row hr
    · rw [show side = true from hside]
      exact (h.2.1 row hr).resolve_right (fun he => Bool.noConfusion (hfinite.symm.trans he.1))
  · intro a i b j hpair
    change (c.labelledOpen h).shape.pairing (c.dartNumber (c.openSlotDart (.inl ⟨a, i⟩))) =
      c.dartNumber (c.openSlotDart (.inl ⟨b, j⟩)) at hpair
    rw [c.labelledOpen_pairing] at hpair
    have hside := congrArg Prod.snd (c.dartNumber.injective hpair)
    change (!(c.taggedRows.get a).1) = (c.taggedRows.get b).1 at hside
    change (c.taggedRows.get a).1 ≠ (c.taggedRows.get b).1
    intro he
    rw [← he] at hside
    have hn (b : Bool) : (!b) ≠ b := by cases b <;> decide
    exact hn _ hside

theorem labelledOpen_boundaryMeetsSide {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (side : Bool)
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = !side) :
    Bridge.BoundaryMeetsSide (c.labelledOpen h) side := by
  intro b
  change Fin c.legs.length at b
  obtain ⟨slot, hs⟩ := (c.openSlotDart_bijective h).2 (flipPerm c (c.legs.get b))
  have hbit : (c.openSlotDart slot).2 = side := by
    rw [hs]
    change (!(c.legs.get b).2) = side
    rw [hside]
    simp
  rcases slot with ⟨v, j⟩ | k
  · refine ⟨v, j, ?_, hbit⟩
    change (c.labelledOpen h).shape.pairing (c.dartNumber (c.legs.get b)) =
      c.dartNumber (c.openSlotDart (.inl ⟨v, j⟩))
    exact (c.labelledOpen_pairing h _).trans (congrArg c.dartNumber hs.symm)
  · have hn (b : Bool) : (!b) ≠ b := by cases b <;> decide
    exact (hn side ((hside k).symm.trans hbit)).elim

section Value

open scoped BigOperators
variable {K : Type} [CommSemiring K] {q : ℕ}

private theorem rowValue_toHolant {e : ℕ} (side : List (Signature K q))
    (a : Fin e → Fin q) (row : Row e) :
    Statement.rowValue (side.map Signature.toHolant) a row.toHolant = rowValue side a row := by
  unfold Statement.rowValue rowValue
  split
  · rename_i h
    have h' : row.label < side.length := by simpa only [Row.toHolant, List.length_map] using h
    rw [dite_eq_left h']
    have hs : (side.map Signature.toHolant).get ⟨row.toHolant.label, h⟩ =
        (side.get ⟨row.label, h'⟩).toHolant := by simp [Row.toHolant]
    let eval (s : Statement.Signature K q) :=
      if harity : row.ports.length = s.arity then
        s.table fun i => a (row.ports.get ⟨i.val, harity.symm ▸ i.isLt⟩)
      else 0
    exact congrArg eval hs
  · rename_i h
    have h' : ¬row.label < side.length := by simpa only [Row.toHolant, List.length_map] using h
    rw [dite_eq_right h']

private theorem openVertex_weight (p : Palette K q) (h : c.WellFormed p)
    (a : Fin c.edgeCount → Fin q) (v : c.OpenVertex) :
    Bridge.closedPaletteSignature p.toHolant (c.openArity v)
      ((c.taggedRows.get v).1, (c.taggedRows.get v).2.label)
      (fun i => Bridge.closedFlagAssignment c.toHolant a
        ((c.labelledOpen h).shape.portFlag v i)) =
      rowValue (if (c.taggedRows.get v).1 then p.right else p.left) a (c.taggedRows.get v).2 := by
  let row := (c.taggedRows.get v).2
  let side := (c.taggedRows.get v).1
  have hassign :
      (fun i : Fin (c.openArity v) => Bridge.closedFlagAssignment c.toHolant a
        ((c.labelledOpen h).shape.portFlag v i)) =
      fun i => a (row.ports.get i.rev) := by
    funext i
    change a ((c.dartNumber.symm (c.dartNumber (row.ports.get i.rev, side))).1) = _
    rw [Equiv.symm_apply_apply]
  rw [hassign]
  change Bridge.closedPaletteSignature p.toHolant row.ports.length (side, row.label)
    (fun i => a (row.ports.get i.rev)) = rowValue (if side then p.right else p.left) a row
  cases side with
  | false =>
    refine (Bridge.closedPaletteSignature_left_row p.toHolant row.toHolant
      (fun i => a (row.ports.get i.rev))).trans ?_
    simp only [Fin.rev_rev]
    exact (Bridge.rowSignature_edgeAssignment _ row.toHolant a).trans
      (rowValue_toHolant _ a row)
  | true =>
    refine (Bridge.closedPaletteSignature_right_row p.toHolant row.toHolant
      (fun i => a (row.ports.get i.rev))).trans ?_
    simp only [Fin.rev_rev]
    exact (Bridge.rowSignature_edgeAssignment _ row.toHolant a).trans
      (rowValue_toHolant _ a row)

private theorem labelledOpen_assignmentWeight (p : Palette K q) (h : c.WellFormed p)
    (hfinite : p.equalities = false) (a : Fin c.edgeCount → Fin q) :
    ((c.labelledOpen h).denote (c.labelledOpen_wellFormed h)
        (Bridge.closedPaletteSignature p.toHolant)).assignmentWeight
      (Bridge.closedFlagAssignment c.toHolant a) = c.weight p a := by
  let f (entry : Bool × Row c.edgeCount) :=
    rowValue (if entry.1 then p.right else p.left) a entry.2
  calc
    _ = ∏ v : c.OpenVertex, f (c.taggedRows.get v) := by
      apply Finset.prod_congr rfl
      intro v _
      exact c.openVertex_weight p h a v
    _ = (c.taggedRows.map f).prod := Fin.prod_univ_fun_getElem _ _
    _ = _ := by
      have hright : structuralValue p a = rowValue p.right a :=
        funext fun row => by simp [structuralValue, hfinite]
      simp [taggedRows, f, List.map_map, Function.comp_def, Code.weight, hright]

private theorem labelledOpen_compatible (p : Palette K q) (h : c.WellFormed p)
    (flags : Fin (c.edgeCount * 2) → Fin q) (boundary : Fin c.legs.length → Fin q) :
    ((c.labelledOpen h).denote (c.labelledOpen_wellFormed h)
      (Bridge.closedPaletteSignature p.toHolant)).Compatible flags boundary ↔
      Bridge.ClosedFlagCompatible c.toHolant flags ∧
        ∀ i, flags (c.dartNumber (c.legs.get i)) = boundary i := by
  constructor
  · intro hp
    refine ⟨fun dart => ?_, hp.2⟩
    have he := hp.1 (c.dartNumber dart)
    change flags ((c.labelledOpen h).shape.pairing (c.dartNumber dart)) =
      flags (c.dartNumber dart) at he
    rw [c.labelledOpen_pairing h dart] at he
    exact he
  · rintro ⟨hp, hb⟩
    refine ⟨fun flag => ?_, hb⟩
    obtain ⟨dart, rfl⟩ := c.dartNumber.surjective flag
    change flags ((c.labelledOpen h).shape.pairing (c.dartNumber dart)) =
      flags (c.dartNumber dart)
    rw [c.labelledOpen_pairing h dart]
    exact hp dart

/-- The core evaluator gives the same boundary tensor, in the same order. -/
theorem labelledOpen_value (p : Palette K q) (h : c.WellFormed p) (hfinite : p.equalities = false)
    (boundary : Fin c.legs.length → Fin q) :
    ((c.labelledOpen h).denote (c.labelledOpen_wellFormed h)
      (Bridge.closedPaletteSignature p.toHolant)).evaluate boundary = gadgetValue p c boundary := by
  classical
  let D := (c.labelledOpen h).denote (c.labelledOpen_wellFormed h)
    (Bridge.closedPaletteSignature p.toHolant)
  let weight (flags : Fin (c.edgeCount * 2) → Fin q) :=
    if ∀ i, flags (c.dartNumber (c.legs.get i)) = boundary i then D.assignmentWeight flags else 0
  calc
    _ = ∑ flags : Fin (c.edgeCount * 2) → Fin q,
        @ite K (Bridge.ClosedFlagCompatible c.toHolant flags)
          (Bridge.instDecidableClosedFlagCompatible c.toHolant flags) (weight flags) 0 := by
      change D.evaluate boundary = _
      unfold HalfEdge.evaluate
      apply Finset.sum_congr rfl
      intro flags _
      have hcircles : D.circles = 0 := rfl
      have hcompat := c.labelledOpen_compatible p h flags boundary
      change D.Compatible flags boundary ↔ _ at hcompat
      simp only [hcircles, pow_zero, one_mul, hcompat, weight]
      split_ifs <;> simp_all
    _ = ∑ a : Fin c.edgeCount → Fin q, weight (Bridge.closedFlagAssignment c.toHolant a) :=
      Bridge.closedAssignment_sum c.toHolant q weight
    _ = _ := by
      unfold gadgetValue
      apply Finset.sum_congr rfl
      intro a _
      have hb (i : Fin c.legs.length) :
          Bridge.closedFlagAssignment c.toHolant a (c.dartNumber (c.legs.get i)) =
            a (c.legs.get i).1 := by
        change a ((c.dartNumber.symm (c.dartNumber (c.legs.get i))).1) = _
        rw [Equiv.symm_apply_apply]
      simp only [weight, hb, D, labelledOpen_assignmentWeight c p h hfinite]

end Value

/-- Turn a plane open code and its tensor identity into a core substitution certificate. -/
def labelledOpen_adjoinedGadgetRealization {q : ℕ} (P : Undec.Presentation q)
    (left right : List (Statement.Signature P.K q)) (n : ℕ) (label : Bool × ℕ)
    (h : c.WellFormed P.palette) (hp : c.IsPlane) (hfinite : P.palette.equalities = false)
    (width : c.legs.length = n) (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = !label.1)
    (scalar : P.K) (hs : scalar ≠ 0) (payload : (Fin n → Fin q) → P.K)
    (value : ∀ x, gadgetValue P.palette c x =
      scalar * payload (x ∘ (finCongr width).symm))
    (labelValue : ∀ x : Fin n → Fin q,
      Bridge.closedPaletteSignature (P.toHolant.palette.extend left right) n label x =
        payload (x ∘ Fin.revPerm)) :
    Bridge.AdjoinedGadgetRealization P.toHolant left right n label where
  gadget := c.labelledOpen h
  plane := c.labelledOpen_palettePlaneCode h hp hfinite
  interfaceEq := width
  boundary := c.labelledOpen_boundaryMeetsSide h label.1 hside
  scalar := scalar
  scalar_ne_zero := hs
  realizes x := by
    let boundary := (x ∘ finCongr width) ∘ Fin.revPerm
    calc
      _ = gadgetValue P.palette c boundary := c.labelledOpen_value P.palette h hfinite boundary
      _ = scalar * payload (boundary ∘ (finCongr width).symm) := value boundary
      _ = _ := by
        rw [labelValue]
        have hb : boundary ∘ (finCongr width).symm = x ∘ Fin.revPerm := by
          funext i
          apply congrArg x
          change finCongr width (((finCongr width).symm i).rev) = i.rev
          exact Fin.ext (by simp [width])
        exact congrArg (fun a => scalar * payload a) hb

end

end Undec.Code
