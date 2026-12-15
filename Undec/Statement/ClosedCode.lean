module

public import Undec.Statement.Defs
public import Undec.Core.Holant.Statement.Defs

/-! Closed network codes and fixed finite palettes in the Holant library. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant

/-- View a row as a row of the Holant library. -/
def Row.toHolant {e : ℕ} (row : Row e) : Statement.Row e :=
  ⟨row.label, row.ports⟩

/-- View a Holant row as a row of an open or closed network. -/
def Row.ofHolant {e : ℕ} (row : Statement.Row e) : Row e :=
  ⟨row.label, row.ports⟩

@[simp] theorem Row.ofHolant_toHolant {e : ℕ} (row : Row e) :
    ofHolant row.toHolant = row := by cases row; rfl

@[simp] theorem Row.toHolant_ofHolant {e : ℕ} (row : Statement.Row e) :
    (ofHolant row).toHolant = row := by cases row; rfl

/-- Keep the rows and edges of the code. This represents the same network when the code is closed. -/
def Code.toHolant (c : Code) : Statement.RawCode :=
  ⟨c.edgeCount, c.left.map Row.toHolant, c.right.map Row.toHolant⟩

/-- A Holant input code has no dangling legs. -/
def Code.ofHolant (c : Statement.RawCode) : Code :=
  ⟨c.edgeCount, c.left.map Row.ofHolant, c.right.map Row.ofHolant, []⟩

@[simp] theorem Code.toHolant_ofHolant (c : Statement.RawCode) :
    (ofHolant c).toHolant = c := by
  cases c
  simp [ofHolant, toHolant, List.map_map, Function.comp_def]

@[simp] theorem Code.ofHolant_toHolant (c : Code) (h : c.legs = []) :
    ofHolant c.toHolant = c := by
  cases c
  simp_all [ofHolant, toHolant, List.map_map, Function.comp_def]

/-- The same table as a signature of the Holant library. -/
def Signature.toHolant {K : Type} {d : ℕ} (s : Signature K d) : Statement.Signature K d :=
  ⟨s.arity, s.table⟩

/-- The listed signatures of a palette. -/
def Palette.toHolant {K : Type} {d : ℕ} (p : Palette K d) : Statement.Palette K d :=
  ⟨p.left.map Signature.toHolant, p.right.map Signature.toHolant⟩

/-- The presentation of the listed signatures in the same rational coordinates. -/
def Presentation.toHolant {d : ℕ} (P : Presentation d) : Statement.Presentation d where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := P.palette.toHolant

private theorem rowValid_toHolant {K : Type} {d e : ℕ}
    (side : List (Signature K d)) (row : Row e) :
    row.toHolant.Valid (side.map Signature.toHolant) ↔ row.Valid side := by
  simp [Statement.Row.Valid, Row.Valid, Row.toHolant, Signature.toHolant]

private theorem sidePorts_toHolant {e : ℕ} (rows : List (Row e)) :
    Statement.sidePorts (rows.map Row.toHolant) = sidePorts rows := by
  simp [Statement.sidePorts, sidePorts, Row.toHolant, List.flatMap_map]

private theorem sideValid_toHolant {K : Type} {d e : ℕ}
    (side : List (Signature K d)) (rows : List (Row e)) :
    (∀ row ∈ rows.map Row.toHolant, row.Valid (side.map Signature.toHolant)) ↔
      ∀ row ∈ rows, row.Valid side := by
  constructor
  · intro h row hrow
    exact (rowValid_toHolant side row).mp (h _ (List.mem_map_of_mem hrow))
  · intro h row hrow
    obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp hrow
    exact (rowValid_toHolant side original).mpr (h _ hmem)

theorem Code.wellFormed_toHolant_iff {K : Type} {d : ℕ} {p : Palette K d}
    (c : Code) (hc : c.legs = []) (hp : p.equalities = false) :
    c.toHolant.WellFormed p.toHolant ↔ c.WellFormed p := by
  simp only [Statement.RawCode.WellFormed, Code.WellFormed, Code.toHolant,
    Palette.toHolant, sidePorts_toHolant,
    Row.ValidStructural, hp, Bool.false_eq_true, false_and, or_false, hc,
    List.count_nil, Nat.add_zero, Nat.zero_le, and_true]
  constructor
  · rintro ⟨hl, hr, hcl, hcr⟩
    exact ⟨(sideValid_toHolant _ _).mp hl, (sideValid_toHolant _ _).mp hr,
      fun e => ⟨hcl e, hcr e⟩⟩
  · rintro ⟨hl, hr, hcount⟩
    exact ⟨(sideValid_toHolant _ _).mpr hl, (sideValid_toHolant _ _).mpr hr,
      fun e => (hcount e).1, fun e => (hcount e).2⟩

private theorem rowValue_toHolant {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (state : Fin e → Fin d) (row : Row e) :
    Statement.rowValue (side.map Signature.toHolant) state row.toHolant =
      rowValue side state row := by
  unfold Statement.rowValue rowValue
  split
  · rename_i h
    have h' : row.label < side.length := by simpa only [Row.toHolant, List.length_map] using h
    rw [dite_eq_left h']
    have hs : (side.map Signature.toHolant).get ⟨row.toHolant.label, h⟩ =
        (side.get ⟨row.label, h'⟩).toHolant := by simp [Row.toHolant]
    let eval (s : Statement.Signature K d) :=
      if harity : row.ports.length = s.arity then
        s.table fun i => state (row.ports.get ⟨i.val, harity.symm ▸ i.isLt⟩)
      else 0
    exact congrArg eval hs
  · rename_i h
    have h' : ¬row.label < side.length := by simpa only [Row.toHolant, List.length_map] using h
    rw [dite_eq_right h']

theorem holant_toHolant {K : Type} [CommSemiring K] {d : ℕ}
    {p : Palette K d} (hp : p.equalities = false) (c : Code) :
    Statement.holant p.toHolant c.toHolant = holant p c := by
  have hright (state : Fin c.edgeCount → Fin d) : structuralValue p state = rowValue p.right state :=
    funext fun row => by simp [structuralValue, hp]
  simp [Statement.holant, Palette.toHolant, Code.toHolant, holant, Code.weight, hright,
    List.map_map, Function.comp_def, rowValue_toHolant]
  rfl

end Undec
