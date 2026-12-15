module

public import Undec.SingleConstraint.EncodeConstraintRows
public import Undec.SingleConstraint.SubdivideConstraintRows
public import Undec.SingleConstraint.PlanarClosure

/-! The three-value network bound in the exact code model of Theorem D. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source
open Undec.Network
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

variable {q w : ℕ}

/-- The internal vertex's port flags in its given cyclic order. -/
def diagramPortRow (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount) :
    List (Fin g.shape.flagCount) :=
  List.ofFn (g.shape.portFlag v)

/-- The flag row of the distinguished outer vertex. -/
def diagramBoundaryRow (g : OrderedGadget Qbar q w) : List (Fin g.shape.flagCount) :=
  List.ofFn g.shape.boundaryFlag

@[simp] theorem diagramBoundaryRow_length (g : OrderedGadget Qbar q w) :
    (diagramBoundaryRow g).length = w :=
  List.length_ofFn.trans g.boundaryCount_eq

private theorem portFlag_injective (g : OrderedGadget Qbar q w) :
    Function.Injective (fun x : Σ v, Fin (g.shape.arity v) => g.shape.portFlag x.1 x.2) := by
  rintro ⟨x, xp⟩ ⟨y, yp⟩ eq
  apply Sum.inl_injective (β := Fin g.shape.boundaryCount)
  apply (flagSlotEquiv g.shape g.wellFormed).injective
  simpa only [flagSlotEquiv_apply_port] using eq

private theorem vertexPortFlag_injective (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount) :
    Function.Injective (g.shape.portFlag v) := by
  intro i j eq
  have same : (⟨v, i⟩ : Σ v, Fin (g.shape.arity v)) = ⟨v, j⟩ := portFlag_injective g eq
  exact Sigma.mk.inj_iff.mp same |>.2 |> eq_of_heq

private theorem boundaryFlag_injective (g : OrderedGadget Qbar q w) :
    Function.Injective g.shape.boundaryFlag := by
  intro a b eq
  apply Sum.inr_injective (α := Σ v, Fin (g.shape.arity v))
  apply (flagSlotEquiv g.shape g.wellFormed).injective
  simpa only [flagSlotEquiv_apply_boundary] using eq

private theorem boundaryRow_disjoint (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount) :
    (diagramBoundaryRow g).Disjoint (diagramPortRow g v) := by
  intro d hd hp
  obtain ⟨b, hb⟩ := List.mem_ofFn.mp hd
  obtain ⟨p, hp⟩ := List.mem_ofFn.mp hp
  let e := flagSlotEquiv g.shape g.wellFormed
  have same : (Sum.inr b : FlagSlot g.shape) = Sum.inl ⟨v, p⟩ :=
    e.injective (by simpa only [e, flagSlotEquiv_apply_port, flagSlotEquiv_apply_boundary] using hb.trans hp.symm)
  cases same

/-- The diagram's canonical map in the port order used by the network encoding. -/
noncomputable abbrev diagramRotationMap (g : OrderedGadget Qbar q w) (plane : g.IsComponentwiseOuterPlane) :
    MapCode :=
  (canonicalMap g.shape g.wellFormed).reverseRotation plane.1

/-- The diagram remains planar with the reversed rotation convention. -/
theorem diagramRotationMap_planar (g : OrderedGadget Qbar q w) (plane : g.IsComponentwiseOuterPlane) :
    (diagramRotationMap g plane).IsPlanar :=
  ConstraintRows.reverseRotation_isPlanar _ plane

private theorem follows_of_predecessor {α : Type*} [DecidableEq α] {n : ℕ}
    (r : Equiv.Perm α) (f : Fin n → α) (injective : Function.Injective f)
    (rotation : ∀ i, r (f i) = f ((finRotate n).symm i)) {d : α} (hd : d ∈ List.ofFn f) :
    (List.ofFn f).formPerm d = r.symm d := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  have step := List.formPerm_apply_getElem (List.ofFn f) (List.nodup_ofFn_ofInjective injective) i.val (by simp)
  simp only [List.length_ofFn, List.getElem_ofFn] at step
  have next : (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n) = finRotate n i := by
    apply Fin.ext
    simp [finRotate_apply, Fin.add_def, Nat.add_mod_mod]
  rw [step, next]
  apply r.injective
  rw [Equiv.apply_symm_apply, rotation, Equiv.symm_apply_apply]

/-- The outer vertex and internal vertices give all the rows of the diagram map. -/
theorem diagramRotationMap_vertexRows (g : OrderedGadget Qbar q w) (plane : g.IsComponentwiseOuterPlane) :
    VertexRows (diagramRotationMap g plane).rotation (diagramBoundaryRow g :: List.ofFn (diagramPortRow g)) := by
  let e := flagSlotEquiv g.shape g.wellFormed
  let r := (canonicalMap g.shape g.wellFormed).rotationPermutation plane.1
  change @VertexRows (Fin g.shape.flagCount) _ r.symm (diagramBoundaryRow g :: List.ofFn (diagramPortRow g))
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro row hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.nodup_ofFn_ofInjective (boundaryFlag_injective g)
      · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
        exact List.nodup_ofFn_ofInjective (vertexPortFlag_injective g v)
    · rw [List.pairwise_cons, List.pairwise_ofFn]
      constructor
      · intro row hr
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
        exact boundaryRow_disjoint g v
      · intro v z hvz d hv hz
        obtain ⟨a, ha⟩ := List.mem_ofFn.mp hv
        obtain ⟨b, hb⟩ := List.mem_ofFn.mp hz
        have eq : (⟨v, a⟩ : Σ v, Fin (g.shape.arity v)) = ⟨z, b⟩ :=
          portFlag_injective g (ha.trans hb.symm)
        exact (ne_of_lt hvz) (congrArg Sigma.fst eq)
  · intro d
    obtain ⟨slot, rfl⟩ := e.surjective d
    rcases slot with ⟨v, p⟩ | b
    · exact List.mem_flatten.mpr ⟨diagramPortRow g v, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨v, rfl⟩),
        List.mem_ofFn.mpr ⟨p, (flagSlotEquiv_apply_port g.shape g.wellFormed v p).symm⟩⟩
    · exact List.mem_flatten.mpr ⟨diagramBoundaryRow g, List.mem_cons_self,
        List.mem_ofFn.mpr ⟨b, (flagSlotEquiv_apply_boundary g.shape g.wellFormed b).symm⟩⟩
  · intro row hr d hd
    rcases List.mem_cons.mp hr with rfl | hr
    · exact follows_of_predecessor r _ (boundaryFlag_injective g)
        (canonicalRotation_boundary g.shape g.wellFormed) hd
    · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      exact follows_of_predecessor r _ (vertexPortFlag_injective g v)
        (canonicalRotation_port g.shape g.wellFormed v) hd

/-- A closed diagram has only its internal cyclic rows. -/
theorem closedDiagram_vertexRows (g : OrderedGadget Qbar q 0) (plane : g.IsComponentwiseOuterPlane) :
    VertexRows (diagramRotationMap g plane).rotation (List.ofFn (diagramPortRow g)) := by
  have empty : diagramBoundaryRow g = [] := List.length_eq_zero_iff.mp (diagramBoundaryRow_length g)
  obtain ⟨nodup, covers, follows⟩ := diagramRotationMap_vertexRows g plane
  simp only [empty, List.flatten_cons, List.nil_append] at nodup covers
  exact ⟨nodup, covers, fun row hr => follows row (List.mem_cons_of_mem _ hr)⟩

/-- Split a finite enumeration at the given block boundary. -/
theorem ofFn_split_at {A : Type} {n m l : ℕ} (h : n = m + l) (f : Fin n → A) :
    List.ofFn f =
      List.ofFn (fun i : Fin m => f ((Fin.castAdd l i).cast h.symm)) ++
        List.ofFn (fun i : Fin l => f ((Fin.natAdd m i).cast h.symm)) := by
  rw [List.ofFn_congr h, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

private theorem perm_positions {A : Type} {l r : List A} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l r h ih =>
      obtain ⟨e, he⟩ := ih
      let lifted := (finSuccEquiv l.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv r.length).symm)
      refine ⟨lifted, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simp [lifted]
      | succ j =>
        have hj : lifted j.succ = (e j).succ := by
          simp only [lifted, Equiv.trans_apply, finSuccEquiv_succ]
          exact finSuccEquiv_symm_some (e j)
        exact (he j).trans ((congrArg (fun i : Fin (r.length + 1) => (a :: r).get i) hj).symm)
  | swap a b l =>
      let e : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
      refine ⟨e, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e]
      · refine Fin.cases ?_ (fun j => ?_) j
        · have he : (0 : Fin (l.length + 1)).succ = 1 := rfl
          rw [he]
          simp [e]
        · have ne₀ : j.succ.succ ≠ 0 := by simp
          have ne₁ : j.succ.succ ≠ 1 := by
            intro he
            have := congrArg Fin.val he
            simp at this
          exact (congrArg (fun j : Fin (l.length + 2) => (a :: b :: l).get j)
            (Equiv.swap_apply_of_ne_of_ne ne₀ ne₁)).symm
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨e, he⟩ := ih₁
      obtain ⟨f, hf⟩ := ih₂
      exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

private abbrev tensorAt (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount) :
    Signature Qbar q := ⟨g.shape.arity v, g.signature v⟩

private theorem portRow_weight (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount)
    (s : Fin g.shape.flagCount → Fin q) :
    ConstraintRows.rowWeight (tensorAt g v) s (diagramPortRow g v) =
      g.signature v (fun i => s (g.shape.portFlag v i)) := by
  unfold ConstraintRows.rowWeight
  have len : (diagramPortRow g v).length = (tensorAt g v).arity := List.length_ofFn
  rw [dite_eq_left len]
  congr 1
  funext i
  simp [diagramPortRow]

private theorem portRow_equality (g : OrderedGadget Qbar q w) (v : Fin g.shape.vertexCount)
    (eq : tensorAt g v = Undec.equality Qbar q (g.shape.arity v))
    (s : Fin g.shape.flagCount → Fin q) :
    g.signature v (fun i => s (g.shape.portFlag v i)) =
      if Monochromatic (diagramPortRow g v) s then 1 else 0 := by
  rw [← portRow_weight g v, eq, ConstraintRows.rowWeight]
  have len : (diagramPortRow g v).length = g.shape.arity v := List.length_ofFn
  rw [dite_eq_left (show (diagramPortRow g v).length = (equality Qbar q (g.shape.arity v)).arity from len)]
  have const : (∀ i j, s (g.shape.portFlag v i) = s (g.shape.portFlag v j)) ↔
      Monochromatic (diagramPortRow g v) s := by
    constructor
    · intro h x hx y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact h i j
    · exact fun h i j => h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  change (if ∀ i j : Fin (g.shape.arity v), s ((diagramPortRow g v).get (i.cast len.symm)) =
      s ((diagramPortRow g v).get (j.cast len.symm)) then 1 else 0) = _
  simp only [diagramPortRow, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, const]

/-- The exact value of a drawing with marked copies of a constraint, equality
vertices, and a prescribed boundary state. -/
theorem value_of_diagram_split {k l : ℕ} (F : Signature Qbar q)
    (g : OrderedGadget Qbar q w) (plane : g.IsComponentwiseOuterPlane) (x : Fin w → Fin q)
    (order : Fin (k + l) ≃ Fin g.shape.vertexCount)
    (sigL : ∀ i : Fin k,
      (⟨g.shape.arity (order (Fin.castAdd l i)), g.signature (order (Fin.castAdd l i))⟩ :
        Signature Qbar q) = F)
    (sigR : ∀ i : Fin l,
      (⟨g.shape.arity (order (Fin.natAdd k i)), g.signature (order (Fin.natAdd k i))⟩ :
        Signature Qbar q) = equality Qbar q (g.shape.arity (order (Fin.natAdd k i)))) :
    let map := diagramRotationMap g plane
    let left := List.ofFn (fun i : Fin k => diagramPortRow g (order (Fin.castAdd l i)))
    let right := List.ofFn (fun i : Fin l => diagramPortRow g (order (Fin.natAdd k i)))
    g.evaluate x = (q : Qbar) ^ g.shape.circles *
      ∑ s : EqualityColouring map.pairing right q,
        if ∀ i, s.val (g.shape.boundaryFlag i) = x (g.boundaryEquiv i) then
          ConstraintRows.constraintWeight F left s.val else 0 := by
  classical
  let map := diagramRotationMap g plane
  let vL (i : Fin k) := order (Fin.castAdd l i)
  let vR (i : Fin l) := order (Fin.natAdd k i)
  let left : List (List (Fin map.dartCount)) := List.ofFn (diagramPortRow g ∘ vL)
  let right : List (List (Fin map.dartCount)) := List.ofFn (diagramPortRow g ∘ vR)
  let V (s : Fin map.dartCount → Fin q) := ConstraintRows.constraintWeight F left s
  let pin (s : Fin map.dartCount → Fin q) := ∀ i, s (g.shape.boundaryFlag i) = x (g.boundaryEquiv i)
  let ok (s : Fin map.dartCount → Fin q) := ∀ row ∈ right, Monochromatic row s
  let paired (s : Fin map.dartCount → Fin q) := ∀ d, s (map.pairing d) = s d
  have leftValue (s : Fin map.dartCount → Fin q) :
      (∏ i : Fin k, g.signature (vL i) (fun j => s (g.shape.portFlag (vL i) j))) = V s := by
    unfold V ConstraintRows.constraintWeight left
    rw [List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro i _
    have entry : tensorAt g (vL i) = F := sigL i
    rw [← portRow_weight g (vL i), entry]
    rfl
  have rightValue (s : Fin map.dartCount → Fin q) :
      (∏ i : Fin l, g.signature (vR i) (fun j => s (g.shape.portFlag (vR i) j))) =
        if ok s then 1 else 0 := by
    have each (i : Fin l) := portRow_equality g (vR i) (sigR i) s
    simp_rw [each]
    by_cases good : ok s
    · rw [ite_eq_left good]
      exact Finset.prod_eq_one (fun i _ => ite_eq_left (good _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    · rw [ite_eq_right good]
      obtain ⟨row, h⟩ := not_forall.mp good
      obtain ⟨mem, fail⟩ := not_imp.mp h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fail)
  let coefficient : Qbar := (q : Qbar) ^ g.shape.circles
  let totals (s : Fin map.dartCount → Fin q) :=
    ∏ i, g.signature i (fun j => s (g.shape.portFlag i j))
  have split (s) : totals s = V s * (if ok s then 1 else 0) := by
    let e := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k + l)).trans order
    unfold totals
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (leftValue s) (rightValue s)
  let diagram := g.shape.denote g.wellFormed g.signature
  have compatible (s : Fin map.dartCount → Fin q) :
      diagram.Compatible s (x ∘ g.boundaryEquiv) ↔ paired s ∧ pin s := Iff.rfl
  change (∑ s : Fin map.dartCount → Fin q,
      if diagram.Compatible s (x ∘ g.boundaryEquiv) then coefficient * totals s else 0) =
    coefficient * ∑ s : EqualityColouring map.pairing right q, if pin s.val then V s.val else 0
  conv_rhs => rw [Finset.mul_sum]
  calc
    _ = ∑ s : Fin map.dartCount → Fin q,
        if paired s ∧ ok s then coefficient * (if pin s then V s else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [split s]
      by_cases hp : paired s
      · by_cases hb : pin s
        · rw [ite_eq_left ((compatible s).mpr ⟨hp, hb⟩)]
          by_cases he : ok s <;>
            simp only [hp, hb, he, and_self, and_false, ite_true, ite_false, mul_one, mul_zero]
        · rw [ite_eq_right (fun h => hb ((compatible s).mp h).2)]
          simp only [hb, ite_false, mul_zero, ite_self]
      · rw [ite_eq_right (fun h => hp ((compatible s).mp h).1), ite_eq_right (fun h => hp h.1)]
    _ = ∑ s ∈ Finset.univ.filter (fun s => paired s ∧ ok s),
        coefficient * (if pin s then V s else 0) := (Finset.sum_filter ..).symm
    _ = _ := Finset.sum_subtype (p := fun s => paired s ∧ ok s)
      (Finset.univ.filter _) (fun s => by simp) _

/-- The exact value of a closed drawing whose marked initial block carries
one constraint and whose remaining vertices are equality tensors. -/
theorem value_of_closedDiagram_split {k l : ℕ} (F : Signature Qbar q)
    (g : OrderedGadget Qbar q 0) (plane : g.IsComponentwiseOuterPlane)
    (order : Fin (k + l) ≃ Fin g.shape.vertexCount)
    (sigL : ∀ i : Fin k,
      (⟨g.shape.arity (order (Fin.castAdd l i)), g.signature (order (Fin.castAdd l i))⟩ :
        Signature Qbar q) = F)
    (sigR : ∀ i : Fin l,
      (⟨g.shape.arity (order (Fin.natAdd k i)), g.signature (order (Fin.natAdd k i))⟩ :
        Signature Qbar q) = equality Qbar q (g.shape.arity (order (Fin.natAdd k i)))) :
    let map := diagramRotationMap g plane
    let left := List.ofFn (fun i : Fin k => diagramPortRow g (order (Fin.castAdd l i)))
    let right := List.ofFn (fun i : Fin l => diagramPortRow g (order (Fin.natAdd k i)))
    g.evaluate Fin.elim0 = (q : Qbar) ^ g.shape.circles *
      ∑ s : EqualityColouring map.pairing right q, ConstraintRows.constraintWeight F left s.val := by
  have noPins (s : Fin g.shape.flagCount → Fin q) :
      ∀ i, s (g.shape.boundaryFlag i) = (Fin.elim0 : Fin 0 → Fin q) (g.boundaryEquiv i) :=
    fun i => Fin.elim0 (g.boundaryEquiv i)
  have value := value_of_diagram_split F g plane Fin.elim0 order sigL sigR
  simpa only [noPins, implies_true, ite_true] using value

/-- Convert a planar gadget with designated copies of one constraint and equality
tensors elsewhere to a closed Challenge network. -/
theorem hasNetwork_of_closedDiagram_perm {k : ℕ} (F : Signature Qbar q)
    (g : OrderedGadget Qbar q 0) (plane : g.IsComponentwiseOuterPlane)
    (nonzero : g.evaluate Fin.elim0 ≠ 0) (extras : List (Signature Qbar q))
    (contents : (vertexContents g).Perm (List.replicate k F ++ extras))
    (extraEq : ∀ t ∈ extras, t = Undec.equality Qbar q t.arity) (pos : 1 ≤ k) :
    HasNetwork F k := by
  classical
  let map := diagramRotationMap g plane
  let target := List.replicate k F ++ extras
  have ht : g.shape.vertexCount = target.length := (vertexContents_length g).symm.trans contents.length_eq
  have hc : g.shape.vertexCount = k + extras.length := ht.trans (by simp [target])
  obtain ⟨e, he⟩ := perm_positions contents.symm
  let order : Equiv.Perm (Fin g.shape.vertexCount) :=
    (finCongr ht).trans (e.trans (finCongr (vertexContents_length g)))
  have hOrder : List.ofFn (tensorAt g ∘ order) = target := by
    calc
      _ = List.ofFn target.get := by
        rw [List.ofFn_congr ht]
        congr 1
        funext i
        have hi : order (i.cast ht.symm) = (e i).cast (vertexContents_length g) := by simp [order]; rfl
        change tensorAt g (order (i.cast ht.symm)) = target.get i
        rw [hi]
        have hv : (vertexContents g).get (e i) = tensorAt g ((e i).cast (vertexContents_length g)) :=
          List.get_ofFn _ _
        exact hv.symm.trans (he i).symm
      _ = _ := List.ofFn_get target
  let vL (i : Fin k) := order ((Fin.castAdd extras.length i).cast hc.symm)
  let vR (i : Fin extras.length) := order ((Fin.natAdd k i).cast hc.symm)
  let left : List (List (Fin map.dartCount)) := List.ofFn (diagramPortRow g ∘ vL)
  let right : List (List (Fin map.dartCount)) := List.ofFn (diagramPortRow g ∘ vR)
  have rows : VertexRows map.rotation (right ++ left) := by
    have all := (closedDiagram_vertexRows g plane).perm (order.ofFn_comp_perm (diagramPortRow g)).symm
    have equal : List.ofFn (diagramPortRow g ∘ order) = left ++ right := ofFn_split_at hc _
    exact (equal ▸ all).perm List.perm_append_comm
  have splitContents : List.ofFn (tensorAt g ∘ vL) ++ List.ofFn (tensorAt g ∘ vR) =
      List.replicate k F ++ extras := (ofFn_split_at hc (tensorAt g ∘ order)).symm.trans hOrder
  have leftContents : List.ofFn (tensorAt g ∘ vL) = List.replicate k F :=
    List.append_inj_left splitContents (by simp)
  have rightContents : List.ofFn (tensorAt g ∘ vR) = extras :=
    List.append_inj_right splitContents (by simp)
  have sigL (i : Fin k) : tensorAt g (vL i) = F := by
    have h := congrArg (fun l : List (Signature Qbar q) => l[i.val]?) leftContents
    simpa [i.isLt, Function.comp_def] using h
  have sigR (i : Fin extras.length) :
      tensorAt g (vR i) = Undec.equality Qbar q (g.shape.arity (vR i)) := by
    have hmem : tensorAt g (vR i) ∈ extras := rightContents ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    exact extraEq _ hmem
  have arity : ∀ row ∈ left, row.length = F.arity := by
    intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn.trans (congrArg Signature.arity (sigL i))
  have value :
      g.evaluate Fin.elim0 = (q : Qbar) ^ g.shape.circles *
        ∑ s : EqualityColouring map.pairing right q, ConstraintRows.constraintWeight F left s.val :=
    value_of_closedDiagram_split F g plane ((finCongr hc.symm).trans order) sigL sigR
  obtain ⟨new, len, hval⟩ := ConstraintRows.of_planar_rows map (diagramRotationMap_planar g plane) F left right rows arity
  have hnew : new.value F ≠ 0 := by
    intro zero
    exact nonzero (by rw [value, ← hval, zero, mul_zero])
  have hk : new.left.length = k := len.trans List.length_ofFn
  exact new.hasNetwork F (hk.symm ▸ pos) hk.le hnew

/-- Convert a planar gadget with an initial block of identical constraint
tensors and equality tensors elsewhere to a closed Challenge network. -/
theorem hasNetwork_of_closedDiagram {k : ℕ} (F : Signature Qbar q)
    (g : OrderedGadget Qbar q 0) (plane : g.IsComponentwiseOuterPlane)
    (nonzero : g.evaluate Fin.elim0 ≠ 0) (extras : List (Signature Qbar q))
    (contents : vertexContents g = List.replicate k F ++ extras)
    (extraEq : ∀ t ∈ extras, t = Undec.equality Qbar q t.arity) (pos : 1 ≤ k) :
    HasNetwork F k :=
  hasNetwork_of_closedDiagram_perm F g plane nonzero extras (List.Perm.of_eq contents) extraEq pos

/-- A nonzero nullary constraint gives a network with one isolated vertex. -/
theorem hasNetwork_of_nullary {d : ℕ} (F : Signature Qbar d) (arity : F.arity = 0)
    (nonzero : F.table ≠ 0) : HasNetwork F 1 := by
  obtain ⟨n, table⟩ := F
  change n = 0 at arity
  subst n
  let scalar : Signature Qbar d := ⟨0, table⟩
  have value : (vertexCorolla scalar).evaluate Fin.elim0 ≠ 0 := by
    rw [evaluate_vertexCorolla]
    intro zero
    apply nonzero
    funext state
    exact (Subsingleton.elim _ state) ▸ zero
  exact hasNetwork_of_closedDiagram scalar (vertexCorolla scalar) (vertexCorolla_planar scalar)
    value [] (by simp) (by simp) le_rfl

/-- On at most three values, every nonzero single constraint has a nonzero
closed planar network with at most three constraint vertices. -/
theorem hasNetwork_of_belowFourValues (d : ℕ) (F : Signature Qbar d) (hd : d ≤ 3)
    (nonzero : F.table ≠ 0) : HasNetwork F 3 := by
  by_cases arity : F.arity = 0
  · obtain ⟨c, net, pos, copies, value⟩ := hasNetwork_of_nullary F arity nonzero
    exact ⟨c, net, pos, copies.trans (by decide), value⟩
  · obtain ⟨k, pos, bound, g, plane, ne, extra, contents, eq⟩ :=
      exists_nonzero_threeColourPlanarDiagram (padToThree F) (padToThree_nonzero hd F nonzero)
    obtain ⟨c, net, hpos, hlen, hne⟩ := hasNetwork_of_closedDiagram _ g plane ne extra contents eq pos
    exact hasNetwork_of_padToThree hd F ⟨c, net, hpos, hlen.trans bound, hne⟩

end Undec.SingleConstraint
