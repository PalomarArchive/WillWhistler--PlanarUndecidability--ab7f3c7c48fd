module

public import Undec.Statement.Defs

/-! Change of coefficients for network and gadget codes, including implicit equalities. -/

@[expose] public section

namespace Undec

/-- Change a row's edge numbers while keeping its label and port order. -/
abbrev Row.mapEdges {e f : ℕ} (g : Fin e → Fin f) (row : Row e) : Row f :=
  ⟨row.label, row.ports.map g⟩

theorem rowValue_mapEdges {K : Type} [Zero K] {d e f : ℕ} (g : Fin e → Fin f)
    (state : Fin f → Fin d) (side : List (Signature K d)) (row : Row e) :
    rowValue side state (row.mapEdges g) = rowValue side (state ∘ g) row := by
  simp [rowValue, List.getElem_map]

theorem structuralValue_mapEdges {K : Type} [Zero K] [One K] {d e f : ℕ} (g : Fin e → Fin f)
    (state : Fin f → Fin d) (p : Palette K d) (row : Row e) :
    structuralValue p state (row.mapEdges g) = structuralValue p (state ∘ g) row := by
  simp [structuralValue, rowValue_mapEdges, Function.comp_def]

variable {K L M : Type} [CommSemiring K] [CommSemiring L] [CommSemiring M]
variable {d e : ℕ} (f : K →+* L)

@[simp] theorem Signature.map_map (g : L →+* M) (s : Signature K d) :
    (s.map f).map g = s.map (g.comp f) :=
  rfl

@[simp] theorem Palette.map_map (g : L →+* M) (p : Palette K d) :
    (p.map f).map g = p.map (g.comp f) := by
  simp [Palette.map, List.map_map, Function.comp_def]

@[simp] theorem equality_map (k : ℕ) : (equality K d k).map f = equality L d k := by
  unfold equality Signature.map
  congr
  funext x
  change f (if ∀ (i j : Fin k), x i = x j then 1 else 0) =
    (if ∀ (i j : Fin k), x i = x j then 1 else 0)
  split_ifs <;> simp

@[simp] theorem Row.valid_map_iff (side : List (Signature K d)) (row : Row e) :
    row.Valid (side.map (Signature.map f)) ↔ row.Valid side := by
  simp [Row.Valid, Signature.map]

@[simp] theorem Row.validStructural_map_iff (p : Palette K d) (row : Row e) :
    row.ValidStructural (p.map f) ↔ row.ValidStructural p := by
  simp [Row.ValidStructural, Palette.map]

@[simp] theorem Code.wellFormed_map_iff (p : Palette K d) (c : Code) :
    c.WellFormed (p.map f) ↔ c.WellFormed p := by
  simp [Code.WellFormed, show (p.map f).left = p.left.map (Signature.map f) from rfl]

@[simp] theorem Code.isNetwork_map_iff (p : Palette K d) (c : Code) :
    c.IsNetwork (p.map f) ↔ c.IsNetwork p := by
  simp [Code.IsNetwork]

@[simp] theorem rowValue_map (side : List (Signature K d))
    (state : Fin e → Fin d) (row : Row e) :
    rowValue (side.map (Signature.map f)) state row = f (rowValue side state row) := by
  by_cases h : row.label < side.length
  · have hm : row.label < (side.map (Signature.map f)).length := by simpa using h
    have entry : (side.map (Signature.map f)).get ⟨row.label, hm⟩ =
        (side.get ⟨row.label, h⟩).map f := by simp
    let atRow (sig : Signature L d) :=
      if ha : row.ports.length = sig.arity then
        sig.table (fun i => state (row.ports.get ⟨i.val, ha.symm ▸ i.isLt⟩))
      else 0
    unfold rowValue
    rw [dite_eq_left hm, dite_eq_left h]
    change atRow ((side.map (Signature.map f)).get ⟨row.label, hm⟩) = _
    rw [entry]
    dsimp only [atRow, Signature.map]
    split_ifs <;> simp
  · have hm : ¬ row.label < (side.map (Signature.map f)).length := by simpa using h
    simp only [rowValue, dite_eq_right h, dite_eq_right hm, map_zero]

@[simp] theorem structuralValue_map (p : Palette K d) (state : Fin e → Fin d) (row : Row e) :
    structuralValue (p.map f) state row = f (structuralValue p state row) := by
  simp only [structuralValue, Palette.map, List.length_map]
  split
  · split <;> simp_all
  · simp_all

@[simp] theorem Code.weight_map (p : Palette K d) (c : Code)
    (state : Fin c.edgeCount → Fin d) : c.weight (p.map f) state = f (c.weight p state) := by
  have hl : c.left.map (rowValue (p.map f).left state) =
      c.left.map (fun row => f (rowValue p.left state row)) :=
    List.map_congr_left fun row _ => rowValue_map f p.left state row
  have hr : c.right.map (structuralValue (p.map f) state) =
      c.right.map (fun row => f (structuralValue p state row)) :=
    List.map_congr_left fun row _ => structuralValue_map f p state row
  simp only [Code.weight, map_mul, map_list_prod, List.map_map, Function.comp_def, hl, hr]

@[simp] theorem holant_map (p : Palette K d) (c : Code) :
    holant (p.map f) c = f (holant p c) := by
  simp only [holant, Code.weight_map, map_sum]

@[simp] theorem gadgetValue_map (p : Palette K d) (c : Code) (x : Fin c.legs.length → Fin d) :
    gadgetValue (p.map f) c x = f (gadgetValue p c x) := by
  simp only [gadgetValue, map_sum]
  apply Finset.sum_congr rfl
  intro state _
  split <;> simp_all

end Undec
