module

public import Undec.Network.TileAlgorithm
public import Undec.Network.FreeEdges

/-! Finite structural tables and unit-weight backgrounds for the tile evaluator. -/

@[expose] public section

namespace Undec.TileAlgorithm

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

noncomputable section

variable {q : ℕ} {Γ : Type} (P : Presentation q) (L : Lettering q Γ)

/-- The switched condition for a palette with the switch at its first label. -/
def firstLabel (i : ℕ) : Bool := decide (i = 0)

variable {P L} (switch : Signature Qbar q) (words : List (List (Fin q)))

private theorem tileLabel {p : Palette Qbar q} (left : p.left = switch :: words.map (fun w => L.tile w.get))
    (j : Fin p.left.length) (nonfirst : ¬firstLabel j.val) :
    ∃ i : Fin words.length, j.val = i.val + 1 ∧ p.left.get j = L.tile (words.get i).get := by
  have pos : 0 < j.val := Nat.pos_of_ne_zero fun h => nonfirst (decide_eq_true h)
  have leftLength : p.left.length = words.length + 1 :=
    (congrArg List.length left).trans (by simp)
  have bound : j.val < words.length + 1 := j.isLt.trans_le leftLength.le
  let i : Fin words.length := ⟨j.val - 1, by omega⟩
  have index : j.val = i.val + 1 := by dsimp [i]; omega
  refine ⟨i, index, Option.some_injective _ ?_⟩
  calc
    some (p.left.get j) = p.left[j.val]? := (List.getElem?_eq_getElem j.isLt).symm
    _ = (switch :: words.map (fun w => L.tile w.get))[i.val + 1]? := by rw [index, left]
    _ = some (L.tile (words.get i).get) := by simp

/-- The exact tile certificate at each non-switch label. -/
theorem tiledOutside_firstLabel_palette {p : Palette Qbar q}
    (left : p.left = switch :: words.map (fun w => L.tile w.get)) : L.TiledOutside p firstLabel := by
  intro j hj
  obtain ⟨i, _, atLabel⟩ := tileLabel switch words left j hj
  rw [atLabel]
  exact ⟨L.tileCertificate (words.get i).get⟩

variable (left : P.denotation.left = switch :: words.map (fun w => L.tile w.get))

include left in
/-- The exact tile certificate for a presented palette. -/
theorem tiledOutside_firstLabel : L.TiledOutside P.denotation firstLabel :=
  tiledOutside_firstLabel_palette switch words left

/-- Supply the left lookup tables when every background constraint is an
unscaled tile, together with a certified program for the structural side. -/
def unitBackground (weights : Finset P.K) (zero : (0 : P.K) ∈ weights) (one : (1 : P.K) ∈ weights)
    (right : Program FlatRow (Bridge.FiniteWeight P.toHolant weights)
      flatRowEncoding (Bridge.finiteWeightEncoding P.toHolant weights))
    (right_correct : ∀ (e : ℕ) (r : Row e), r.ValidStructural P.denotation →
      ∀ a : Fin e → Fin q,
        P.intoQbar (right.run (r.label, r.ports.map fun j => (a j).val)).val =
          (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j))) :
    Data P L firstLabel where
  weights := weights
  zero_mem := zero
  words := [] :: words.map (List.map Fin.val)
  scalars := ⟨0, zero⟩ :: words.map (fun _ => ⟨1, one⟩)
  right := right
  switch_zero := fun i chosen => by
    have eq : i = 0 := of_decide_eq_true chosen
    subst i
    rfl
  tile := by
    intro j hj
    obtain ⟨i, index, atLabel⟩ := tileLabel switch words left j hj
    let word := words.get i
    let same (S : Signature Qbar q) : Prop := ∃ cert : L.TileCertificate S,
      (([] :: words.map (List.map Fin.val))[j.val]?).getD [] = List.ofFn (fun l => (cert.letters l).val) ∧
      P.intoQbar (((⟨0, zero⟩ :: words.map (fun _ => (⟨1, one⟩ : Bridge.FiniteWeight P.toHolant weights)))[j.val]?).getD
        ⟨0, zero⟩).val = cert.scalar
    change same (P.denotation.left.get j)
    rw [atLabel]
    refine ⟨L.tileCertificate word.get, ?_, ?_⟩
    · simp only [index, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some, Option.getD_some, Lettering.tileCertificate]
      change word.map Fin.val = List.ofFn (Fin.val ∘ word.get)
      rw [← List.map_ofFn, List.ofFn_get]
    · simp [index, i.isLt, Lettering.tileCertificate]
  right_correct := right_correct

end

end Undec.TileAlgorithm
