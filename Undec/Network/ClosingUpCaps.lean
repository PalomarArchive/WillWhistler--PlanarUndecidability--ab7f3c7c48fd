module

public import Undec.Network.BinaryWireCaps
public import Undec.Network.CloseBoundary

/-! Realizing the marked plane picture of a closing tile using an arbitrary paired wire. -/

@[expose] public section

namespace Undec.Network.ClosingUp

open Caps

variable {A Γ : Type} {q : ℕ}

/-- The tensor product of the letters in a word, in their cyclic order. -/
noncomputable def wordTile (L : Lettering q Γ) (colour : A → Fin q) (word : List A) : Signature Qbar q :=
  L.tile (fun i => colour (word.get i))

@[simp] theorem wordTile_arity (L : Lettering q Γ) (colour : A → Fin q) (word : List A) :
    (wordTile L colour word).arity = word.length := rfl

/-- The finite relator set represented by a list of words. -/
abbrev relators (words : List (List A)) : Set (List A) := {w | w ∈ words}

/-- List the designated tile first, followed by the relators in both orientations.
The only structural tensor is the given binary wire. -/
noncomputable def palette (L : Lettering q Γ) (colour : A → Fin q) (dual : A → A)
    (relations : List (List A)) (word : List A) (wire : (Fin 2 → Fin q) → Qbar) : Palette Qbar q where
  left := wordTile L colour word :: (relations ++ relations.map (inverseWord dual)).map (wordTile L colour)
  right := [⟨2, wire⟩]
  equalities := false

/-- Evaluate the wire on two literal letters. -/
noncomputable def wireOnLetters (L : Lettering q Γ) (colour : A → Fin q)
    (wire : (Fin 2 → Fin q) → Qbar) (a b : A) : Qbar :=
  (⟨2, wire⟩ : Signature Qbar q).onLetters ![L.letter (colour a), L.letter (colour b)]

variable (L : Lettering q Γ) (colour : A → Fin q) (dual : A → A)
variable (relations : List (List A)) (word : List A) (wire : (Fin 2 → Fin q) → Qbar)

theorem orientedRelators_iff_mem {w : List A} :
    w ∈ orientedRelators dual (relators relations) ↔ w ∈ relations ++ relations.map (inverseWord dual) := by
  unfold orientedRelators
  rw [List.mem_append]
  constructor
  · rintro (r | ⟨r, hr, eq⟩)
    · exact Or.inl r
    · exact Or.inr (List.mem_map.mpr ⟨r, hr, eq⟩)
  · rintro (r | r)
    · exact Or.inl r
    · obtain ⟨u, hu, eq⟩ := List.mem_map.mp r
      exact Or.inr ⟨u, hu, eq⟩

theorem structuralTensor_eq_wire {e : ℕ} (row : Row e)
    (valid : row.ValidStructural (palette L colour dual relations word wire)) :
    row.structuralTensor (palette L colour dual relations word wire) = ⟨2, wire⟩ := by
  let p := palette L colour dual relations word wire
  have onlyListed : row.Valid p.right := valid.resolve_right (by simp [palette])
  obtain ⟨bound, arity⟩ := onlyListed
  have signature : p.right.get ⟨row.label, bound⟩ = ⟨2, wire⟩ := by
    have mem := List.get_mem p.right ⟨row.label, bound⟩
    simpa only [p, palette, List.mem_singleton] using mem
  exact (row.structuralTensor_eq_listed p bound).trans ((row.listedTensor_eq _ bound arity).trans signature)

private theorem tiledSwitch_unit :
    tiledSwitch L colour word (fun _ : Fin 0 → Fin q => 1) = wordTile L colour word := by
  unfold tiledSwitch wordTile Lettering.tile
  simp

/-- Subdivide the picture's edges with copies of the actual wire and fill the
hub with the designated tile. The fixed letter assignment contributes a
nonzero scalar. -/
theorem exists_closure_of_picture
    (P : NumberedPicture dual (insert word (orientedRelators dual (relators relations))) word)
    (pair : ∀ a, wireOnLetters L colour wire a (dual a) ≠ 0) :
    ∃ c : Code, c.IsNetwork (palette L colour dual relations word wire) ∧ c.Contains 0 ∧
      holant (palette L colour dual relations word wire) c ≠ 0 := by
  classical
  let p := palette L colour dual relations word wire
  let labels (ports : List (Fin P.map.dartCount)) := wordTile L colour (ports.map P.letter)
  have available (ports : List (Fin P.map.dartCount)) (hp : ports ∈ P.internalDarts) :
      ∃ i : Fin p.left.length, p.left.get i = labels ports := by
    apply List.mem_iff_get.mp
    rcases P.internal_words ports hp with same | background
    · exact List.mem_cons.mpr (Or.inl (congrArg (wordTile L colour) same))
    · exact List.mem_cons.mpr (Or.inr (List.mem_map_of_mem ((orientedRelators_iff_mem dual relations).mp background)))
  have tiles (ports : List (Fin P.map.dartCount)) (mem : ports ∈ P.internalDarts) :
      ∃ i : Fin p.left.length, p.left.get i =
        L.tile (fun j : Fin ports.length => colour (P.letter (ports.get j))) := by
    obtain ⟨i, eq⟩ := available ports mem
    exact ⟨i, eq.trans (NumberedPicture.tile_of_row_word L colour P.letter ports).symm⟩
  have wires (e : ℕ) (r : Row e) (label : r.label = 0) (arity : r.ports.length = 2) :
      r.ValidStructural p ∧ r.structuralTensor p = ⟨2, wire⟩ := by
    have valid : r.ValidStructural p := Or.inl ⟨by simp [p, palette, label], by
      simpa [p, palette, label] using arity⟩
    exact ⟨valid, structuralTensor_eq_wire L colour dual relations word wire r valid⟩
  let hub : Fin p.left.length := ⟨0, Nat.zero_lt_succ _⟩
  have hub_eq : p.left.get hub = tiledSwitch L colour word (fun _ : Fin 0 → Fin q => 1) :=
    (tiledSwitch_unit L colour word).symm
  obtain ⟨c, well, plane, present, _, width, _, scalar, scalar_ne, value⟩ :=
    P.attached_wire_realizes_with_arity L colour p (fun _ : Fin 0 → Fin q => 1) hub 0 wire
      hub_eq tiles wires pair
  have closed : c.legs = [] := List.length_eq_zero_iff.mp width
  let pin : Fin c.legs.length → Fin q := fun i => Fin.elim0 (i.cast width)
  have final := value pin
  rw [c.gadgetValue_closed p closed, mul_one] at final
  exact ⟨c, ⟨closed, well, plane⟩, present, final.symm ▸ scalar_ne⟩

end Undec.Network.ClosingUp
