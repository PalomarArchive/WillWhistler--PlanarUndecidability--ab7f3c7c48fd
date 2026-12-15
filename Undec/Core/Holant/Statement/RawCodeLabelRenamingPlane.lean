module

public import Undec.Core.Holant.Statement.Defs

/-!
# Plane embeddings ignore signature labels

A row's label selects its tensor; the planar rotation system uses only
its ordered ports. Relabelling either shore preserves the underlying
dart system, active vertices, and Euler certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

def Row.mapLabel {e : ℕ} (f : ℕ → ℕ) (row : Row e) : Row e :=
  { row with label := f row.label }

def RawCode.mapLabels (code : RawCode)
    (left right : ℕ → ℕ) : RawCode :=
  { edgeCount := code.edgeCount
    left := code.left.map (Row.mapLabel left)
    right := code.right.map (Row.mapLabel right) }

@[simp] theorem Row.mapLabel_ports {e : ℕ}
    (f : ℕ → ℕ) (row : Row e) :
    (row.mapLabel f).ports = row.ports := rfl

@[simp] theorem Row.mapLabel_nextPort {e : ℕ}
    (f : ℕ → ℕ) (row : Row e)
    (index : Fin row.ports.length) :
    (row.mapLabel f).nextPort index = row.nextPort index := rfl

@[simp] theorem sidePorts_mapLabel {e : ℕ}
    (f : ℕ → ℕ) (rows : List (Row e)) :
    sidePorts (rows.map (Row.mapLabel f)) = sidePorts rows := by
  simp [sidePorts, List.flatMap_map, Row.mapLabel]

private theorem rotationMatches_mapLabels
    (code : RawCode) (left right : ℕ → ℕ)
    (rotation : Equiv.Perm (Dart code)) :
    RotationMatches (code.mapLabels left right) rotation ↔
      RotationMatches code rotation := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro row hrow index
      have h := hleft (row.mapLabel left)
        (by exact List.mem_map.mpr ⟨row, hrow, rfl⟩) index
      exact h
    · intro row hrow index
      have h := hright (row.mapLabel right)
        (by exact List.mem_map.mpr ⟨row, hrow, rfl⟩) index
      exact h
  · rintro ⟨hleft, hright⟩
    constructor
    · intro row hrow index
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      exact hleft old hold index
    · intro row hrow index
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      exact hright old hold index

private theorem filteredMappedRows_length
    {e : ℕ} (f : ℕ → ℕ) (rows : List (Row e)) :
    ((rows.map (Row.mapLabel f)).filter
      (fun row => !row.ports.isEmpty)).length =
    (rows.filter (fun row => !row.ports.isEmpty)).length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      by_cases h : row.ports = []
      · simpa [Row.mapLabel, h] using ih
      · simpa [Row.mapLabel, h] using congrArg Nat.succ ih

@[simp] theorem RawCode.activeVertexCount_mapLabels
    (code : RawCode) (left right : ℕ → ℕ) :
    activeVertexCount (code.mapLabels left right) =
      activeVertexCount code := by
  simp only [activeVertexCount, RawCode.mapLabels]
  rw [filteredMappedRows_length left, filteredMappedRows_length right]

/-- Changing only row labels preserves a witnessed planar embedding. -/
theorem RawCode.isPlane_mapLabels
    (code : RawCode) (left right : ℕ → ℕ)
    (hplane : code.IsPlane) :
    (code.mapLabels left right).IsPlane := by
  obtain ⟨rotation, hrotation, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · exact (rotationMatches_mapLabels code left right rotation).2 hrotation
  · change (activeVertexCount (code.mapLabels left right) : ℤ) -
        (code.edgeCount : ℤ) +
        (orbitCount code (facePerm code rotation) : ℤ) =
          2 * (componentCount code rotation : ℤ)
    rw [RawCode.activeVertexCount_mapLabels]
    exact heuler

end Undec.Core.Holant.Statement
