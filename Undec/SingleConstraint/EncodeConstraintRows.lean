module

public import Undec.SingleConstraint.CompressEqualities
public import Undec.SingleConstraint.PadValues
public import Undec.Network.CloseBoundary

/-! Encoding a bipartite rotation map with one constraint as a closed network. -/

@[expose] public section

namespace Undec.SingleConstraint.RawConstraintRows

open Undec.Core.Holant.Source
open Undec.Network
open scoped Classical BigOperators

open ConstraintRows (constraintWeight constraintWeight_map rowWeight)

variable {q : ℕ} (P : RawConstraintRows)

private abbrev Left := {dart : Fin P.map.dartCount // dart ∈ P.left.flatten}

private theorem left_or_right (dart : Fin P.map.dartCount) :
    dart ∈ P.left.flatten ∨ dart ∈ P.right.flatten := by
  simpa only [List.flatten_append, List.mem_append, or_comm] using P.vertexRows.covers dart

private theorem right_not_left (dart : Fin P.map.dartCount) (hr : dart ∈ P.right.flatten) :
    dart ∉ P.left.flatten := by
  intro hl
  have nd : (P.right.flatten ++ P.left.flatten).Nodup := by
    simpa only [List.flatten_append] using P.vertexRows.nodup
  exact List.disjoint_of_nodup_append nd hr hl

private theorem mate_left (bipartite : P.IsBipartite) (dart : Fin P.map.dartCount) :
    P.map.pairing dart ∈ P.left.flatten ↔ dart ∉ P.left.flatten := by
  refine ⟨fun h1 h2 => P.no_constraint_edge dart h2 h1, fun hr => ?_⟩
  have hr' := (P.left_or_right dart).resolve_left hr
  exact (P.left_or_right (P.map.pairing dart)).resolve_right (bipartite dart hr')

private noncomputable def dartSplit (bipartite : P.IsBipartite) :
    Fin P.map.dartCount ≃ (Fin (Fintype.card P.Left) × Bool) where
  toFun dart := if h : dart ∈ P.left.flatten then
    (Fintype.equivFin P.Left ⟨dart, h⟩, false)
    else (Fintype.equivFin P.Left ⟨P.map.pairing dart, (P.mate_left bipartite dart).mpr h⟩, true)
  invFun tag := if tag.2 then P.map.pairing ((Fintype.equivFin P.Left).symm tag.1).val
    else ((Fintype.equivFin P.Left).symm tag.1).val
  left_inv dart := by
    dsimp only
    by_cases h : dart ∈ P.left.flatten
    · rw [dite_eq_left h]
      simp
    · rw [dite_eq_right h]
      simp [P.planar.1.2.1 dart]
  right_inv := by
    rintro ⟨edge, tag⟩
    let dart := (Fintype.equivFin P.Left).symm edge
    have hin : dart.val ∈ P.left.flatten := dart.property
    have hout := P.no_constraint_edge dart.val hin
    cases tag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change (if h : dart.val ∈ P.left.flatten then (Fintype.equivFin P.Left ⟨dart.val, h⟩, false)
        else _) = (edge, false)
      rw [dite_eq_left hin]
      exact Prod.ext ((Fintype.equivFin P.Left).apply_symm_apply edge) rfl
    · simp only [↓reduceIte]
      change (if h : P.map.pairing dart.val ∈ P.left.flatten then _ else _) = (edge, true)
      rw [dite_eq_right hout]
      have hp : (⟨P.map.pairing (P.map.pairing dart.val),
          (P.mate_left bipartite _).mpr hout⟩ : P.Left) = dart :=
        Subtype.ext (P.planar.1.2.1 dart.val)
      rw [hp]
      exact Prod.ext ((Fintype.equivFin P.Left).apply_symm_apply edge) rfl

private theorem dartSplit_left (bipartite : P.IsBipartite) (d : Fin P.map.dartCount)
    (hl : d ∈ P.left.flatten) :
    P.dartSplit bipartite d = (Fintype.equivFin P.Left ⟨d, hl⟩, false) := by
  change (if h : d ∈ P.left.flatten then (Fintype.equivFin P.Left ⟨d, h⟩, false) else _) = _
  rw [dite_eq_left hl]

private theorem dartSplit_right (bipartite : P.IsBipartite) (d : Fin P.map.dartCount)
    (hr : d ∉ P.left.flatten) :
    P.dartSplit bipartite d =
      (Fintype.equivFin P.Left ⟨P.map.pairing d, (P.mate_left bipartite d).mpr hr⟩, true) := by
  change (if h : d ∈ P.left.flatten then _
    else (Fintype.equivFin P.Left ⟨P.map.pairing d, (P.mate_left bipartite d).mpr h⟩, true)) = _
  rw [dite_eq_right hr]

private theorem dartSplit_pair (bipartite : P.IsBipartite) (d : Fin P.map.dartCount) :
    P.dartSplit bipartite (P.map.pairing d) =
      ((P.dartSplit bipartite d).1, !(P.dartSplit bipartite d).2) := by
  by_cases h : d ∈ P.left.flatten
  · rw [P.dartSplit_left bipartite d h, P.dartSplit_right bipartite _ (P.no_constraint_edge d h)]
    have eq : (⟨P.map.pairing (P.map.pairing d), (P.mate_left bipartite _).mpr
      (P.no_constraint_edge d h)⟩ : P.Left) = ⟨d, h⟩ := Subtype.ext (P.planar.1.2.1 d)
    rw [eq]
    rfl
  · rw [P.dartSplit_right bipartite d h, P.dartSplit_left bipartite _ ((P.mate_left bipartite _).mpr h)]
    rfl

private noncomputable def edgeLabel (bipartite : P.IsBipartite) (d : Fin P.map.dartCount) :
    Fin (Fintype.card P.Left) :=
  (P.dartSplit bipartite d).1

private def selectedRows (openBoundary : Bool) : List (List (Fin P.map.dartCount)) :=
  if openBoundary then P.left.tail else P.left

private def boundaryRow (openBoundary : Bool) : List (Fin P.map.dartCount) :=
  if openBoundary then P.left.headD [] else []

private theorem headD_mem {α : Type} {rows : List (List α)} (h : rows ≠ []) : rows.headD [] ∈ rows := by
  cases rows with
  | nil => exact (h rfl).elim
  | cons head tail => exact List.mem_cons_self

/-- Number the darts on the marked side, optionally exposing its first row
as the ordered boundary. -/
@[no_expose] noncomputable def toCode (bipartite : P.IsBipartite) (openBoundary : Bool) : Code where
  edgeCount := Fintype.card P.Left
  left := (P.selectedRows openBoundary).map (fun row => ⟨0, row.map (P.edgeLabel bipartite)⟩)
  right := P.right.map (fun row => ⟨0, row.map (P.edgeLabel bipartite)⟩)
  legs := (P.boundaryRow openBoundary).reverse.map (Code.tagDart false ∘ P.edgeLabel bipartite)

private theorem tagLeft (bipartite : P.IsBipartite) {row : List (Fin P.map.dartCount)}
    (mem : row ∈ P.left) :
    row.map (Code.tagDart false ∘ P.edgeLabel bipartite) = row.map (P.dartSplit bipartite) := by
  apply List.map_congr_left
  intro d hd
  have h := List.mem_flatten.mpr ⟨row, mem, hd⟩
  simp only [Function.comp_apply, edgeLabel, P.dartSplit_left bipartite d h]
  rfl

private theorem selectedRows_mem (openBoundary : Bool) {row : List (Fin P.map.dartCount)}
    (mem : row ∈ P.selectedRows openBoundary) : row ∈ P.left := by
  cases openBoundary
  · exact mem
  · exact List.mem_of_mem_tail mem

private theorem toCode_vertexRows (bipartite : P.IsBipartite) (openBoundary : Bool) :
    (P.toCode bipartite openBoundary).vertexDartRows =
      ((P.selectedRows openBoundary) ++ P.right).map (List.map (P.dartSplit bipartite)) := by
  unfold Code.vertexDartRows toCode
  simp only [List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro row hr
    change List.map (Code.tagDart false) (row.map (P.edgeLabel bipartite)) = _
    rw [List.map_map]
    exact P.tagLeft bipartite (P.selectedRows_mem openBoundary hr)
  · apply List.map_congr_left
    intro row hr
    change List.map (Code.tagDart true) (row.map (P.edgeLabel bipartite)) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    have h := P.right_not_left d (List.mem_flatten.mpr ⟨row, hr, hd⟩)
    simp only [Function.comp_apply, edgeLabel, P.dartSplit_right bipartite d h]
    rfl

private theorem withBoundaryRows (openBoundary : Bool) :
    VertexRows P.map.rotation (P.boundaryRow openBoundary :: (P.selectedRows openBoundary ++ P.right)) := by
  have full := P.vertexRows.perm (List.perm_append_comm (l₁ := P.right) (l₂ := P.left))
  have emptyHead {rows : List (List (Fin P.map.dartCount))} (ok : VertexRows P.map.rotation rows) :
      VertexRows P.map.rotation ([] :: rows) := by
    refine ⟨ok.nodup, ok.covers, ?_⟩
    intro row mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact ok.follows row rest
  cases openBoundary
  · exact emptyHead full
  · cases h : P.left with
    | nil => simpa only [h, boundaryRow, selectedRows, ite_true, List.headD_nil,
        List.tail_nil, List.nil_append] using emptyHead (show VertexRows P.map.rotation P.right from by simpa [h] using full)
    | cons head tail => simpa only [h, boundaryRow, selectedRows, ite_true,
        List.headD_cons, List.tail_cons, List.cons_append] using full

private noncomputable def transportedRotation (bipartite : P.IsBipartite) (openBoundary : Bool) :
    Equiv.Perm (Dart (P.toCode bipartite openBoundary)) :=
  (P.dartSplit bipartite).permCongr (P.map.rotationPermutation P.planar.1)

private theorem transportedVertexRows (bipartite : P.IsBipartite) (openBoundary : Bool) :
    VertexRows (P.transportedRotation bipartite openBoundary)
      ((P.toCode bipartite openBoundary).legs.reverse :: (P.toCode bipartite openBoundary).vertexDartRows) := by
  have hr := (P.withBoundaryRows openBoundary).map_equiv (P.dartSplit bipartite)
    (r' := P.transportedRotation bipartite openBoundary) (fun d => by
      change _ = P.dartSplit bipartite (P.map.rotation ((P.dartSplit bipartite).symm (P.dartSplit bipartite d)))
      rw [Equiv.symm_apply_apply])
  rw [P.toCode_vertexRows bipartite openBoundary]
  have boundary : (P.toCode bipartite openBoundary).legs.reverse =
      (P.boundaryRow openBoundary).map (P.dartSplit bipartite) := by
    simp only [toCode, List.map_reverse, List.reverse_reverse]
    cases openBoundary
    · rfl
    · by_cases nonempty : P.left ≠ []
      · exact P.tagLeft bipartite (headD_mem nonempty)
      · have empty : P.boundaryRow true = [] := by simp [boundaryRow, not_ne_iff.mp nonempty]
        rw [empty]
        rfl
  rw [boundary]
  exact hr

private theorem toCode_wellFormed (F : Signature Qbar q) (bipartite : P.IsBipartite)
    (openBoundary : Bool) (arity : ∀ row ∈ P.selectedRows openBoundary, row.length = F.arity)
    (noEmpty : ∀ row ∈ P.right, row ≠ []) :
    (P.toCode bipartite openBoundary).WellFormed (cspPalette F) := by
  let c := P.toCode bipartite openBoundary
  apply c.wellFormed_of_vertexRows (P.transportedVertexRows bipartite openBoundary) false
  · intro i
    have mem := List.get_mem c.legs i
    change c.legs.get i ∈ (P.boundaryRow openBoundary).reverse.map _ at mem
    obtain ⟨d, _, hd⟩ := List.mem_map.mp mem
    exact (congrArg Prod.snd hd).symm
  · intro r h
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_lt_one, (List.length_map _).trans (arity row mem)⟩
  · intro r h
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, rfl, fun empty => noEmpty row mem (List.map_eq_nil_iff.mp empty)⟩

private theorem toCode_planar (F : Signature Qbar q) (bipartite : P.IsBipartite)
    (openBoundary : Bool) (arity : ∀ row ∈ P.selectedRows openBoundary, row.length = F.arity)
    (noEmpty : ∀ row ∈ P.right, row ≠ []) :
    (P.toCode bipartite openBoundary).IsPlane := by
  let c := P.toCode bipartite openBoundary
  have well := P.toCode_wellFormed F bipartite openBoundary arity noEmpty
  have hrotate := VertexRows.rotation_eq (P.transportedVertexRows bipartite openBoundary)
    (c.closedDartRows_vertexRows well)
  let map := c.toMapCode well
  let hmap := c.toMapCode_wellFormed well
  let e : Fin P.map.dartCount ≃ Fin map.dartCount := (P.dartSplit bipartite).trans c.dartNumber
  let iso : (P.map.componentPermutationSystem P.planar.1).Isomorphism
      (map.componentPermutationSystem hmap) := {
    pointEquiv := e
    left_commutes := fun d => by
      have hrot : P.dartSplit bipartite (P.map.rotation d) =
          P.transportedRotation bipartite openBoundary (P.dartSplit bipartite d) := by
        change _ = P.dartSplit bipartite (P.map.rotation ((P.dartSplit bipartite).symm (P.dartSplit bipartite d)))
        rw [Equiv.symm_apply_apply]
      exact (congrArg c.dartNumber (hrot.trans (congrFun hrotate (P.dartSplit bipartite d)))).trans
        (c.toMapCode_rotation well (P.dartSplit bipartite d)).symm
    right_commutes := fun d => by
      exact (congrArg c.dartNumber (dartSplit_pair P bipartite d)).trans
        (c.toMapCode_pairing well (P.dartSplit bipartite d)).symm }
  have count : c.edgeCount = P.map.edgeCount := by
    have hcard := Fintype.card_congr (P.dartSplit bipartite)
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
    change Fintype.card P.Left = P.map.dartCount / 2
    exact ((congrArg (· / 2) hcard).trans (Nat.mul_div_cancel _ (by decide : 0 < 2))).symm
  apply (c.isPlane_iff_toMapCode well).mpr
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero hmap).mpr
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hmap, ← iso.eulerPotential_eq]
  rw [show map.edgeCount = c.edgeCount from c.toMapCode_edgeCount well, count,
    ← P.map.componentEulerMeasure_eq_eulerPotential_add_edgeCount P.planar.1]
  exact (P.map.isPlanar_iff_componentEulerMeasure_eq_zero P.planar.1).mp P.planar

/-- Boundary pinning and evaluation as a function of the ordered colour rows. -/
noncomputable def openWeight (F : Signature Qbar q) (boundary : List (Fin q))
    (colours : List (List (Fin q))) : Qbar :=
  if (colours.headD []).reverse = boundary then constraintWeight F colours.tail id else 0

private noncomputable def selectedWeight (F : Signature Qbar q) (openBoundary : Bool)
    (boundary : List (Fin q)) (colours : List (List (Fin q))) : Qbar :=
  if openBoundary then openWeight F boundary colours else constraintWeight F colours id

private theorem toCode_value (F : Signature Qbar q) (bipartite : P.IsBipartite)
    (openBoundary : Bool) (arity : ∀ row ∈ P.selectedRows openBoundary, row.length = F.arity)
    (x : Fin (P.toCode bipartite openBoundary).legs.length → Fin q) :
    gadgetValue (cspPalette F) (P.toCode bipartite openBoundary) x =
      P.value (selectedWeight F openBoundary (List.ofFn x)) := by
  classical
  let c := P.toCode bipartite openBoundary
  let numbering := P.dartSplit bipartite
  let label : Fin P.map.dartCount → Fin c.edgeCount := P.edgeLabel bipartite
  let good (s : Fin c.edgeCount → Fin q) := ∀ row ∈ P.right, Monochromatic row (s ∘ label)
  have restores (s : EqualityColouring P.map.pairing P.right q) (d : Fin P.map.dartCount) :
      s.val (numbering.symm (label d, false)) = s.val d := by
    rcases Bool.eq_false_or_eq_true (numbering d).2 with side | side
    · have eq : numbering (P.map.pairing d) = (label d, false) := by
        change (numbering d).2 = true at side
        change P.dartSplit bipartite (P.map.pairing d) = _
        rw [P.dartSplit_pair bipartite d]
        exact Prod.ext rfl (by change (!(numbering d).2) = false; simp [side])
      exact (congrArg (s.val ∘ numbering.symm) eq.symm).trans
        ((congrArg s.val (numbering.symm_apply_apply (P.map.pairing d))).trans (s.property.1 d))
    · have eq : numbering d = (label d, false) := Prod.ext rfl side
      exact (congrArg (s.val ∘ numbering.symm) eq.symm).trans
        (congrArg s.val (numbering.symm_apply_apply d))
  let colourEquiv : {s : Fin c.edgeCount → Fin q // good s} ≃
      EqualityColouring P.map.pairing P.right q := {
    toFun := fun s => ⟨s.val ∘ label, fun d => by
      change s.val ((P.dartSplit bipartite (P.map.pairing d)).1) = _
      rw [P.dartSplit_pair bipartite d]
      rfl, s.property⟩
    invFun := fun s => ⟨fun e => s.val (numbering.symm (e, false)), by
      change ∀ row ∈ P.right, Monochromatic row (fun d => s.val (numbering.symm (label d, false)))
      rw [funext (restores s)]
      exact s.property.2⟩
    left_inv := fun s => by
      apply Subtype.ext
      funext e
      exact congrArg s.val (congrArg Prod.fst (numbering.apply_symm_apply (e, false)))
    right_inv := fun s => by
      apply Subtype.ext
      funext d
      exact restores s d }
  have readLeft (s : Fin c.edgeCount → Fin q) :
      (c.left.map (rowValue (cspPalette F).left s)).prod = constraintWeight F (P.selectedRows openBoundary) (s ∘ label) := by
    rw [← constraintWeight_map F s label]
    unfold constraintWeight
    congr 1
    change List.map _ ((P.selectedRows openBoundary).map fun row => (⟨0, row.map label⟩ : Row c.edgeCount)) = _
    simp only [List.map_map]
    apply List.map_congr_left
    intro row hrow
    let r : Row c.edgeCount := ⟨0, row.map label⟩
    have hvalid : r.Valid (cspPalette F).left := ⟨Nat.zero_lt_one,
      (List.length_map label).trans (arity row hrow)⟩
    change rowValue (cspPalette F).left s r = rowWeight F s r.ports
    rw [rowValue_singleton F r hvalid, rowWeight]
    have hlen : r.ports.length = F.arity := (List.length_map label).trans (arity row hrow)
    rw [dite_eq_left hlen]
  have readRight (s : Fin c.edgeCount → Fin q) :
      (c.right.map (structuralValue (cspPalette F) s)).prod = if good s then 1 else 0 := by
    have rows : c.right.map (structuralValue (cspPalette F) s) =
        P.right.map (fun row => if Monochromatic row (s ∘ label) then 1 else 0) := by
      change (P.right.map fun row => (⟨0, row.map label⟩ : Row c.edgeCount)).map _ = _
      rw [List.map_map]
      apply List.map_congr_left
      intro row _
      simp only [Function.comp_apply, structuralValue, cspPalette, List.length_nil, and_self, ite_true]
      have eq : (∀ a ∈ row.map label, ∀ b ∈ row.map label, s a = s b) ↔
          Monochromatic row (s ∘ label) := monochromatic_map label row s
      by_cases mono : Monochromatic row (s ∘ label)
      · rw [ite_eq_left (eq.mpr mono), ite_eq_left mono]
      · rw [ite_eq_right (fun h => mono (eq.mp h)), ite_eq_right mono]
    rw [rows]
    by_cases all : good s
    · rw [ite_eq_left all]
      apply List.prod_eq_one
      intro x hx
      obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hx
      exact ite_eq_left (all row mem)
    · rw [ite_eq_right all]
      obtain ⟨row, h⟩ := not_forall.mp all
      obtain ⟨mem, bad⟩ := not_imp.mp h
      exact List.prod_eq_zero (List.mem_map.mpr ⟨row, mem, ite_eq_right bad⟩)
  have pins (s : Fin c.edgeCount → Fin q) :
      (∀ i, s (c.legs.get i).1 = x i) ↔ c.legs.map (s ∘ Prod.fst) = List.ofFn x := by
    have len : (List.ofFn x).length = c.legs.length := List.length_ofFn
    have mapLen : (c.legs.map (s ∘ Prod.fst)).length = c.legs.length := List.length_map _
    constructor
    · intro h
      apply List.ext_getElem (mapLen.trans len.symm)
      intro i ha hb
      simpa only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, List.get_eq_getElem]
        using h ⟨i, mapLen ▸ ha⟩
    · intro h i
      have hi : i.val < (c.legs.map (s ∘ Prod.fst)).length := by rw [mapLen]; exact i.isLt
      have atIndex := List.getElem_of_eq h hi
      simpa only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, List.get_eq_getElem] using atIndex
  let W := selectedWeight F openBoundary (List.ofFn x)
  have selected (s : Fin c.edgeCount → Fin q) :
      (if ∀ i, s (c.legs.get i).1 = x i then constraintWeight F (P.selectedRows openBoundary) (s ∘ label) else 0) =
        W (P.left.map (List.map (s ∘ label))) := by
    cases openBoundary
    · have none : ∀ i, s (c.legs.get i).1 = x i := fun i => Fin.elim0 i
      rw [ite_eq_left none]
      change constraintWeight F P.left (s ∘ label) = constraintWeight F (P.left.map (List.map (s ∘ label))) id
      exact (constraintWeight_map F id (s ∘ label) P.left).symm
    · have boundary : c.legs.map (s ∘ Prod.fst) =
          ((P.left.map (List.map (s ∘ label))).headD []).reverse := by
        simp only [c, toCode, boundaryRow, ite_true, List.map_map, List.map_reverse]
        exact congrArg List.reverse
          (List.headD_map (f := List.map (s ∘ label)) (l := P.left) (a := [])).symm
      have tail : (P.left.map (List.map (s ∘ label))).tail = P.left.tail.map (List.map (s ∘ label)) :=
        List.map_tail.symm
      change _ = openWeight F (List.ofFn x) (P.left.map (List.map (s ∘ label)))
      rw [openWeight, tail, constraintWeight_map]
      change (if ∀ i, s (c.legs.get i).1 = x i then constraintWeight F P.left.tail (s ∘ label) else 0) = _
      exact ite_congr (propext ((pins s).trans (by rw [boundary]))) (fun _ => rfl) (fun _ => rfl)
  calc
    _ = ∑ s : Fin c.edgeCount → Fin q, if good s then W (P.left.map (List.map (s ∘ label))) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Code.weight, readLeft, readRight, ← selected s]
      let pin := ∀ i, s (c.legs.get i).1 = x i
      let V := constraintWeight F (P.selectedRows openBoundary) (s ∘ label)
      change (if pin then V * (if good s then 1 else 0) else 0) =
        if good s then (if pin then V else 0) else 0
      by_cases valid : good s <;> by_cases yes : pin <;>
        simp only [valid, yes, ite_true, ite_false, mul_one, mul_zero]
    _ = ∑ s ∈ Finset.univ.filter good, W (P.left.map (List.map (s ∘ label))) :=
      (Finset.sum_filter ..).symm
    _ = ∑ s : {s : Fin c.edgeCount → Fin q // good s}, W (P.left.map (List.map (s.val ∘ label))) :=
      Finset.sum_subtype (p := good) (Finset.univ.filter good) (fun s => by simp) _
    _ = P.value W := Equiv.sum_comp colourEquiv (fun s => W (P.left.map (List.map s.val)))

/-- A fixed marked diagram with the boundary first normalizes to an actual
open planar code, with one scalar for every constraint and boundary state. -/
theorem exists_uniform_open_code (q : ℕ) {n k w : ℕ}
    (lengths : P.left.map List.length = w :: List.replicate k n) :
    ∃ c : Code, c.IsPlane ∧ c.left.length = k ∧ ∃ width : c.legs.length = w,
      ∃ scalar : Qbar, ∀ table : (Fin n → Fin q) → Qbar,
        c.WellFormed (cspPalette ⟨n, table⟩) ∧ ∀ x : Fin w → Fin q,
        P.value (openWeight ⟨n, table⟩ (List.ofFn x)) =
          scalar * gadgetValue (cspPalette ⟨n, table⟩) c (x ∘ Fin.cast width) := by
  obtain ⟨R, bipartite, noEmpty, lens, scalar, eval⟩ := P.exists_bipartite_uniform q
  have sizes := lens.trans lengths
  obtain ⟨outer, rows, split, outerWidth, rowLens⟩ := List.map_eq_cons_iff.mp sizes
  have arity : ∀ row ∈ R.selectedRows true, row.length = n := by
    intro row mem
    have h : row ∈ rows := by simpa [selectedRows, split] using mem
    exact (List.mem_replicate.mp (rowLens ▸ List.mem_map_of_mem h)).2
  let F₀ : Signature Qbar q := ⟨n, 0⟩
  let c := R.toCode bipartite true
  have width : c.legs.length = w := by simpa [c, toCode, boundaryRow, split] using outerWidth
  refine ⟨c, R.toCode_planar F₀ bipartite true arity noEmpty, ?_, width, scalar, fun table => ?_⟩
  · simpa [c, toCode, selectedRows, split] using congrArg List.length rowLens
  · let F : Signature Qbar q := ⟨n, table⟩
    refine ⟨R.toCode_wellFormed F bipartite true arity noEmpty, fun x => ?_⟩
    rw [eval, R.toCode_value F bipartite true arity]
    congr 2
    exact congrArg (openWeight F) (List.ofFn_congr width.symm x)

end Undec.SingleConstraint.RawConstraintRows

namespace Undec.SingleConstraint.ConstraintRows

open Undec.Core.Holant.Source Undec.Network
open scoped Classical BigOperators

variable {q arity : ℕ} (P : ConstraintRows arity)

/-- The incidence lists obtained by numbering one constraint dart per edge. -/
@[no_expose] noncomputable def toCode (bipartite : P.IsBipartite) : Code :=
  P.toRawConstraintRows.toCode bipartite false

private theorem toCode_wellFormed (F : Signature Qbar q) (P : ConstraintRows F.arity)
    (bipartite : P.IsBipartite) (noEmpty : ∀ row ∈ P.right, row ≠ []) :
    (P.toCode bipartite).WellFormed (cspPalette F) :=
  P.toRawConstraintRows.toCode_wellFormed F bipartite false P.arity_eq noEmpty

private theorem toCode_planar (F : Signature Qbar q) (P : ConstraintRows F.arity)
    (bipartite : P.IsBipartite) (noEmpty : ∀ row ∈ P.right, row ≠ []) :
    (P.toCode bipartite).IsPlane :=
  P.toRawConstraintRows.toCode_planar F bipartite false P.arity_eq noEmpty

private theorem toCode_value (F : Signature Qbar q) (P : ConstraintRows F.arity)
    (bipartite : P.IsBipartite) :
    holant (cspPalette F) (P.toCode bipartite) = P.value F := by
  rw [← Code.gadgetValue_closed (c := P.toCode bipartite) (cspPalette F) rfl Fin.elim0, value_eq_raw]
  exact P.toRawConstraintRows.toCode_value F bipartite false P.arity_eq Fin.elim0

/-- The normalized code and its scalar correction depend only on the row
diagram and the domain. They work for every constraint table of its arity. -/
theorem exists_uniform_code (q : ℕ) {arity : ℕ} (P : ConstraintRows arity) :
    ∃ c : Code, c.legs = [] ∧ c.IsPlane ∧ c.left.length = P.left.length ∧
      ∃ scalar : Qbar, ∀ table : (Fin arity → Fin q) → Qbar,
        c.WellFormed (cspPalette ⟨arity, table⟩) ∧
        P.value ⟨arity, table⟩ = scalar * holant (cspPalette ⟨arity, table⟩) c := by
  obtain ⟨normal, bipartite, noEmpty, len, scalar, eq⟩ := P.exists_bipartite_uniform q
  let F₀ : Signature Qbar q := ⟨arity, 0⟩
  refine ⟨normal.toCode bipartite, rfl, toCode_planar F₀ normal bipartite noEmpty, ?_,
    scalar, fun table => ?_⟩
  · simpa only [toCode, RawConstraintRows.toCode, RawConstraintRows.selectedRows,
      Bool.false_eq_true, ite_false, List.length_map] using len
  · refine ⟨toCode_wellFormed ⟨arity, table⟩ normal bipartite noEmpty, ?_⟩
    rw [toCode_value ⟨arity, table⟩ normal bipartite]
    exact eq table

/-- A nonzero closed constraint/equality diagram gives a valid Challenge network
with exactly its original number of constraint vertices. -/
theorem hasNetwork {b : ℕ} (F : Signature Qbar q) (P : ConstraintRows F.arity)
    (pos : 1 ≤ P.left.length) (bound : P.left.length ≤ b) (ne : P.value F ≠ 0) :
    HasNetwork F b := by
  obtain ⟨normal, bipartite, noEmpty, len, nonzero⟩ := P.exists_bipartite F ne
  refine ⟨normal.toCode bipartite, ⟨rfl, toCode_wellFormed F normal bipartite noEmpty,
    toCode_planar F normal bipartite noEmpty⟩, ?_, ?_, ?_⟩
  · simpa only [toCode, RawConstraintRows.toCode, RawConstraintRows.selectedRows,
      Bool.false_eq_true, ite_false, List.length_map, len] using pos
  · simpa only [toCode, RawConstraintRows.toCode, RawConstraintRows.selectedRows,
      Bool.false_eq_true, ite_false, List.length_map, len] using bound
  · rwa [toCode_value F normal bipartite]

end Undec.SingleConstraint.ConstraintRows
