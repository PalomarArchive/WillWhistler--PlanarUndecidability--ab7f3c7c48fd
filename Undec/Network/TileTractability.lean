module

public import Undec.Network.FinitePaletteField
public import Undec.Network.VariableStructuralProgram
public import Undec.Network.FreeEdges
public import Undec.Network.PresentationAlgorithms

/-! Tractability of palettes whose nonvanishing constraint labels are tiles. -/

@[expose] public section

namespace Undec.Palette

open TileAlgorithm

/-- If the selected constraints vanish and all remaining constraints are tiles,
the exact network problem has a polynomial-time algorithm. -/
theorem polynomialTime_of_vanishing_tiles {q : ℕ} {Γ : Type} (p : Palette Qbar q) (L : Lettering q Γ)
    (selected : ℕ → Bool) (vanishes : ∀ j, selected j → p.Vanishes j) (tiles : L.TiledOutside p selected) :
    p.PolynomialTime := by
  classical
  let tileData (j : Fin p.left.length) : List ℕ × Qbar :=
    if chosen : selected j.val then ([], 0) else
      let certificate := (tiles j chosen).some
      (List.ofFn fun i => (certificate.letters i).val, certificate.scalar)
  let values : (Fin q × Fin q) ⊕ Fin p.left.length → Qbar :=
    Sum.elim (fun pair => L.letter pair.1 pair.2) (fun i => (tileData i).2)
  obtain ⟨P, denotes, constants, lifts⟩ := Presentation.exists_with_constants p values
  subst p
  let words := List.ofFn fun j => (tileData j).1
  let scalars := List.ofFn fun j => constants (Sum.inr j)
  let letters (i x : Fin q) := constants (Sum.inl (i, x))
  let data : VariableData P L selected := {
    words := words
    scalars := scalars
    right := VariableStructural.program P letters
    switch_zero := by
      intro label chosen
      by_cases h : label < P.denotation.left.length
      · let j : Fin P.denotation.left.length := ⟨label, h⟩
        have index : scalars[label]?.getD 0 = constants (Sum.inr j) := by
          simp [scalars, h, j]
        have marked : selected j.val := chosen
        rw [index]
        apply P.intoQbar.injective
        rw [lifts, map_zero]
        change (tileData j).2 = 0
        simp only [tileData, dite_eq_left marked]
      · have outside : scalars.length ≤ label := by simpa [scalars] using Nat.le_of_not_gt h
        rw [List.getElem?_eq_none outside, Option.getD_none]
    tile := by
      intro j active
      refine ⟨(tiles j active).some, ?_, ?_⟩
      · have get : words[j.val]?.getD [] = (tileData j).1 := by
          simp [words, j.isLt]
        rw [get]
        simp only [tileData, dite_eq_right active]
      · have get : scalars[j.val]?.getD 0 = constants (Sum.inr j) := by
          simp [scalars, j.isLt]
        rw [get, lifts]
        change (tileData j).2 = _
        simp only [tileData, dite_eq_right active]
    right_correct := VariableStructural.correct P letters L (fun i x => lifts (Sum.inl (i, x))) }
  exact P.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm vanishes)

/-- Lemma 4.2, stated using inert labels and exact tile certificates. -/
theorem polynomialTime_of_inert_tiles {q : ℕ} {Γ : Type} (p : Palette Qbar q) (L : Lettering q Γ)
    {selected : ℕ → Bool} (inert : p.Inert selected) (tiles : L.TiledOutside p selected) :
    p.PolynomialTime :=
  polynomialTime_of_vanishing_tiles p L selected inert.vanishes tiles

end Undec.Palette
