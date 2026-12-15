module

public import Undec.SingleConstraint.ThreeValues

/-! Encoding an ordered diagram of a single constraint as an open planar #CSP code. -/

@[expose] public section

namespace Undec.SingleConstraint

open Core.Holant.Diagram Core.Holant.Source Network
open scoped BigOperators Classical

variable {q w : ℕ}

private def sideTag (α : Type) : α ⊕ α ≃ α × Bool where
  toFun := Sum.elim (·, false) (·, true)
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases b <;> rfl

private noncomputable def subdividedCode (map : MapCode)
    (outer : List (Fin map.dartCount)) (rows : List (List (Fin map.dartCount))) : Code where
  edgeCount := map.dartCount
  left := rows.map (fun row => ⟨0, row⟩)
  right := (ConstraintRows.wireRows map).map (fun row => ⟨0, row⟩)
  legs := outer.reverse.map (Code.tagDart false)

set_option backward.isDefEq.respectTransparency false in
private theorem subdividedCode_rows (map : MapCode) (well : map.WellFormed)
    (outer : List (Fin map.dartCount)) (rows : List (List (Fin map.dartCount)))
    (geometry : VertexRows map.rotation (outer :: rows)) :
    let code := subdividedCode map outer rows
    let sys := Caps.NumberedPicture.subdividedSystem map well
    VertexRows (sideTag (Fin map.dartCount) ∘ sys.left ∘ (sideTag (Fin map.dartCount)).symm)
      (code.legs.reverse :: code.vertexDartRows) := by
  dsimp only
  have combined := geometry.sum (ConstraintRows.wireRows_valid map well)
  have transport := combined.map_equiv (sideTag (Fin map.dartCount))
    (r' := sideTag _ ∘ (Caps.NumberedPicture.subdividedSystem map well).left ∘ (sideTag _).symm)
    (fun d => by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      cases d <;> rfl)
  have tag (b : Bool) : Code.tagDart (n := map.dartCount) b = fun d => (d, b) := rfl
  simpa only [List.map_append, List.map_cons, List.map_map, List.cons_append, subdividedCode, List.map_reverse,
    List.reverse_reverse, Code.vertexDartRows, Function.comp_def, sideTag, Equiv.coe_fn_mk,
    tag, Sum.elim_inl, Sum.elim_inr]
    using transport

private theorem subdividedCode_wellFormed (F : Signature Qbar q) (map : MapCode)
    (well : map.WellFormed) (outer : List (Fin map.dartCount)) (rows : List (List (Fin map.dartCount)))
    (geometry : VertexRows map.rotation (outer :: rows)) (arity : ∀ r ∈ rows, r.length = F.arity) :
    (subdividedCode map outer rows).WellFormed (cspPalette F) := by
  apply (subdividedCode map outer rows).wellFormed_of_vertexRows
    (subdividedCode_rows map well outer rows geometry) false
  · intro i
    have mem := List.get_mem (subdividedCode map outer rows).legs i
    change (subdividedCode map outer rows).legs.get i ∈ outer.reverse.map (Code.tagDart false) at mem
    obtain ⟨_, _, tag⟩ := List.mem_map.mp mem
    exact (congrArg Prod.snd tag).symm
  · intro r hr
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.zero_lt_one, arity row mem⟩
  · intro r hr
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, rfl⟩ := ConstraintRows.wireRows_member map mem
    exact Or.inr ⟨rfl, rfl, List.cons_ne_nil _ _⟩

private theorem subdividedCode_plane (F : Signature Qbar q) (map : MapCode)
    (plane : map.IsPlanar) (outer : List (Fin map.dartCount)) (rows : List (List (Fin map.dartCount)))
    (geometry : VertexRows map.rotation (outer :: rows)) (arity : ∀ r ∈ rows, r.length = F.arity) :
    (subdividedCode map outer rows).IsPlane := by
  let code := subdividedCode map outer rows
  let h := subdividedCode_wellFormed F map plane.1 outer rows geometry arity
  let M := code.toMapCode h
  let sys := Caps.NumberedPicture.subdividedSystem map plane.1
  let e := (sideTag (Fin map.dartCount)).trans code.dartNumber
  have rotate := (subdividedCode_rows map plane.1 outer rows geometry).rotation_eq
    (code.closedDartRows_vertexRows h)
  let iso : sys.Isomorphism (M.componentPermutationSystem (code.toMapCode_wellFormed h)) := by
    refine ⟨e, fun d => ?_, fun d => ?_⟩
    · have same : sideTag (Fin map.dartCount) (sys.left d) =
          code.canonicalRotation h (sideTag (Fin map.dartCount) d) := by
        have hd := congrFun rotate (sideTag (Fin map.dartCount) d)
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hd
      exact (congrArg code.dartNumber same).trans (code.toMapCode_rotation h _).symm
    · have flip : sideTag _ (sys.right d) = flipPerm code (sideTag _ d) := by cases d <;> rfl
      exact (congrArg code.dartNumber flip).trans (code.toMapCode_pairing h _).symm
  apply (code.isPlane_iff_toMapCode h).mpr
  apply (M.isPlanar_iff_componentEulerMeasure_eq_zero (code.toMapCode_wellFormed h)).mpr
  rw [M.componentEulerMeasure_eq_eulerPotential_add_edgeCount (code.toMapCode_wellFormed h),
    ← iso.eulerPotential_eq, code.toMapCode_edgeCount h]
  exact Caps.NumberedPicture.subdivided_euler map plane

private theorem subdividedCode_structural {map : MapCode} (well : map.WellFormed)
    (outer : List (Fin map.dartCount)) (rows : List (List (Fin map.dartCount)))
    (F : Signature Qbar q) (s : Fin map.dartCount → Fin q) :
    ((subdividedCode map outer rows).right.map (structuralValue (cspPalette F) s)).prod =
      if ∀ d, s (map.pairing d) = s d then 1 else 0 := by
  classical
  let value (row : List (Fin map.dartCount)) := structuralValue (cspPalette F) s ⟨0, row⟩
  change (((ConstraintRows.wireRows map).map fun row => (⟨0, row⟩ : Row map.dartCount)).map
    (structuralValue (cspPalette F) s)).prod = _
  rw [List.map_map]
  change ((ConstraintRows.wireRows map).map value).prod = _
  have eval (row : List (Fin map.dartCount)) :
      value row = if ∀ a ∈ row, ∀ b ∈ row, s a = s b then 1 else 0 := by simp [value, structuralValue, cspPalette]
  by_cases paired : ∀ d, s (map.pairing d) = s d
  · rw [ite_eq_left paired]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hz
    obtain ⟨d, rfl⟩ := ConstraintRows.wireRows_member map hr
    rw [eval, ite_eq_left]
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [paired]
  · push Not at paired
    obtain ⟨d, bad⟩ := paired
    obtain ⟨row, hr, hd, hm⟩ := ConstraintRows.wireRows_contains map well d
    have fails : ¬ ∀ a ∈ row, ∀ b ∈ row, s a = s b := fun e => bad (e _ hm d hd)
    rw [ite_eq_right (fun all => bad (all d))]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨row, hr, (eval row).trans (ite_eq_right fails)⟩)

private theorem row_signature_of_exact (F : Signature Qbar q) (g : OrderedGadget Qbar q w) {k : ℕ}
    (copies : vertexContents g = List.replicate k F) (v : Fin g.shape.vertexCount) :
    (⟨g.shape.arity v, g.signature v⟩ : Signature Qbar q) = F := by
  have mem : (⟨g.shape.arity v, g.signature v⟩ : Signature Qbar q) ∈ vertexContents g :=
    List.mem_ofFn.mpr ⟨v, rfl⟩
  rw [copies] at mem
  exact (List.mem_replicate.mp mem).2

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero open plane diagram containing only copies of `F` gives a planar
#CSP code with the same numbers of copies and boundary legs. The encoding
inserts one binary equality on each wire. -/
theorem openCode_of_exactDiagram (F : Signature Qbar q) (g : OrderedGadget Qbar q w)
    (plane : g.IsComponentwiseOuterPlane) {k : ℕ} (copies : vertexContents g = List.replicate k F)
    (x : Fin w → Fin q) (nonzero : g.evaluate x ≠ 0) :
    ∃ c : Code, c.WellFormed (cspPalette F) ∧ c.IsPlane ∧ c.left.length = k ∧ c.legs.length = w ∧
      ∃ y : Fin c.legs.length → Fin q, gadgetValue (cspPalette F) c y ≠ 0 := by
  classical
  let map := diagramRotationMap g plane
  let rows := List.ofFn (diagramPortRow g)
  let code := subdividedCode map (diagramBoundaryRow g) rows
  have planar := diagramRotationMap_planar g plane
  have geometry := diagramRotationMap_vertexRows g plane
  have sig := row_signature_of_exact F g copies
  have lens (v : Fin g.shape.vertexCount) : (diagramPortRow g v).length = F.arity :=
    List.length_ofFn.trans (congrArg Signature.arity (sig v))
  have arity (r : List (Fin map.dartCount)) (hr : r ∈ rows) : r.length = F.arity := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact lens v
  have numCopies : code.left.length = k := by
    change (rows.map fun row => (⟨0, row⟩ : Row map.dartCount)).length = k
    simpa only [rows, List.length_map, List.length_ofFn, List.length_replicate, vertexContents_length]
      using congrArg List.length copies
  have width : code.legs.length = g.shape.boundaryCount := by
    simp [code, subdividedCode, diagramBoundaryRow]
  let y (j : Fin code.legs.length) := x (g.boundaryEquiv (j.cast width).rev)
  refine ⟨code, subdividedCode_wellFormed F map planar.1 _ _ geometry arity,
    subdividedCode_plane F map planar _ _ geometry arity, numCopies, width.trans g.boundaryCount_eq, y, ?_⟩
  have leg (j : Fin code.legs.length) : (code.legs.get j).1 = g.shape.boundaryFlag ((j.cast width).rev) := by
    simp [code, subdividedCode, diagramBoundaryRow, List.get_eq_getElem, List.getElem_reverse, Code.tagDart]
    apply congrArg g.shape.boundaryFlag
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  let diagram := g.shape.denote g.wellFormed g.signature
  have pinned (s : Fin map.dartCount → Fin q) : (∀ j, s (code.legs.get j).1 = y j) ↔
      ∀ i, s (diagram.boundaryFlag i) = x (g.boundaryEquiv i) := by
    have indices : Function.Surjective (fun j : Fin code.legs.length => (j.cast width).rev) :=
      Fin.rev_surjective.comp (finCongr width).surjective
    simp only [leg, y]
    exact ⟨fun h i => by obtain ⟨j, rfl⟩ := indices i; exact h j, fun h j => h _⟩
  have leftWeight (s : Fin map.dartCount → Fin q) :
      (code.left.map (rowValue (cspPalette F).left s)).prod = diagram.assignmentWeight s := by
    change ((rows.map fun r => (⟨0, r⟩ : Row map.dartCount)).map _).prod = _
    rw [List.map_map, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro v _
    let row : Row map.dartCount := ⟨0, diagramPortRow g v⟩
    change rowValue [F] s row = g.signature v (fun i => s (g.shape.portFlag v i))
    rw [← sig v]
    simp [rowValue, row, diagramPortRow]
  have reads (s : Fin map.dartCount → Fin q) :
      code.weight (cspPalette F) s = diagram.assignmentWeight s *
        (if ∀ d, s (diagram.pairing d) = s d then 1 else 0) := by
    rw [Code.weight, leftWeight, subdividedCode_structural planar.1]
    rfl
  have value : g.evaluate x = (q : Qbar) ^ g.shape.circles * gadgetValue (cspPalette F) code y := by
    unfold OrderedGadget.evaluate HalfEdge.evaluate gadgetValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [reads s]
    change (if diagram.Compatible s (x ∘ g.boundaryEquiv) then
      (q : Qbar) ^ g.shape.circles * diagram.assignmentWeight s else 0) = _
    by_cases pin : ∀ i, s (diagram.boundaryFlag i) = x (g.boundaryEquiv i)
    · rw [ite_eq_left ((pinned s).mpr pin)]
      by_cases pair : ∀ d, s (diagram.pairing d) = s d
      · rw [ite_eq_left (show diagram.Compatible s (x ∘ g.boundaryEquiv) from ⟨pair, pin⟩),
          ite_eq_left pair, mul_one]
      · rw [ite_eq_right (show ¬ diagram.Compatible s (x ∘ g.boundaryEquiv) from fun h => pair h.1),
          ite_eq_right pair, mul_zero, mul_zero]
    · rw [ite_eq_right (show ¬ diagram.Compatible s (x ∘ g.boundaryEquiv) from fun h => pin h.2),
        ite_eq_right (fun h => pin ((pinned s).mp h)), mul_zero]
  intro zero
  exact nonzero (by rw [value, zero, mul_zero])

end Undec.SingleConstraint
