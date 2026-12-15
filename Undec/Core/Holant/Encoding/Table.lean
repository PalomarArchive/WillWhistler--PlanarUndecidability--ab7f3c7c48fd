module

public import Undec.Core.Holant.Encoding.List

/-!
# Length-certified finite tables

Generic conversion lemmas between lists with proved lengths and functions on
finite index types.  Diagram parsers, row-major algebra codes, and later
instance encodings use this common table boundary.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding.Table

/-- Read a list known to have length `count` at a `Fin count` index. -/
def entry {α : Type*} (values : List α) {count : ℕ}
    (hlength : values.length = count) (index : Fin count) : α :=
  values[index.val]'(by omega)

/-- A table entry read through a length proof belongs to its source list. -/
theorem entry_mem {α : Type*} (values : List α) {count : ℕ}
    (hlength : values.length = count) (index : Fin count) :
    entry values hlength index ∈ values := by
  exact List.getElem_mem (by omega)

/-- Enumerating every index of a length-certified table reconstructs the
original list. -/
@[simp]
theorem ofFn_entry {α : Type*} (values : List α) {count : ℕ}
    (hlength : values.length = count) :
    List.ofFn (entry values hlength) = values := by
  subst count
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [entry]

/-- Split the canonical list of a function on `Fin (left + right)` into
its initial and following index segments. -/
theorem ofFn_addSegments {α : Type*} {left right : ℕ}
    (function : Fin (left + right) → α) :
    List.ofFn function =
      List.ofFn
          (fun index : Fin left =>
            function (Fin.castAdd right index)) ++
        List.ofFn
          (fun index : Fin right =>
            function (Fin.natAdd left index)) := by
  calc
    List.ofFn function =
        List.ofFn
          (Fin.append
            (fun index : Fin left =>
              function (Fin.castAdd right index))
            (fun index : Fin right =>
              function (Fin.natAdd left index))) := by
          congr 1
          funext index
          exact
            (Fin.addCases_castAdd_natAdd function index).symm
    _ = _ := List.ofFn_fin_append _ _

/-- Reading a function's canonical list representation recovers the
function value. -/
@[simp]
theorem entry_ofFn {α : Type*} {count : ℕ}
    (function : Fin count → α)
    (hlength : (List.ofFn function).length = count)
    (index : Fin count) :
    entry (List.ofFn function) hlength index = function index := by
  simp [entry]

/-- Reading a mapped canonical table applies the map to the original
function value. -/
@[simp]
theorem entry_map_ofFn {α β : Type*} {count : ℕ}
    (function : Fin count → α) (map : α → β)
    (hlength : ((List.ofFn function).map map).length = count)
    (index : Fin count) :
    entry ((List.ofFn function).map map) hlength index =
      map (function index) := by
  simp [entry]

/-- Read an in-bounds natural-number table as a finite-index table. -/
def boundedEntry (values : List ℕ) {count bound : ℕ}
    (hlength : values.length = count)
    (hbound : ∀ value ∈ values, value < bound)
    (index : Fin count) : Fin bound :=
  ⟨entry values hlength index,
    hbound _ (entry_mem values hlength index)⟩

/-- Enumerating and erasing the bounds of every entry in a bounded table
reconstructs the original natural-number list. -/
@[simp]
theorem map_ofFn_boundedEntry_finVal
    (values : List ℕ) {count bound : ℕ}
    (hlength : values.length = count)
    (hbound : ∀ value ∈ values, value < bound) :
    (List.ofFn (boundedEntry values hlength hbound)).map Fin.val =
      values := by
  subst count
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [boundedEntry, entry]

/-- Reading finite values serialised through `Fin.val` recovers the
original finite value. -/
@[simp]
theorem boundedEntry_map_ofFn_finVal {count bound : ℕ}
    (function : Fin count → Fin bound)
    (hlength :
      ((List.ofFn function).map Fin.val).length = count)
    (hbound :
      ∀ value ∈ (List.ofFn function).map Fin.val, value < bound)
    (index : Fin count) :
    boundedEntry ((List.ofFn function).map Fin.val)
        hlength hbound index =
      function index := by
  apply Fin.ext
  simp [boundedEntry]

/-- The `List.map_ofFn` normal form of a finite-value table also decodes to
the original function. -/
@[simp]
theorem boundedEntry_ofFn_finVal_comp {count bound : ℕ}
    (function : Fin count → Fin bound)
    (hlength :
      (List.ofFn (Fin.val ∘ function)).length = count)
    (hbound :
      ∀ value ∈ List.ofFn (Fin.val ∘ function), value < bound)
    (index : Fin count) :
    boundedEntry (List.ofFn (Fin.val ∘ function))
        hlength hbound index =
      function index := by
  apply Fin.ext
  simp [boundedEntry, Function.comp_apply]

end Undec.Core.Holant.Encoding.Table
