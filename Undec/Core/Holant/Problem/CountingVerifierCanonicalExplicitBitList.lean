module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialBitStreams
public import Undec.Core.Holant.Problem.CountingBooleanExpressionRelation

/-!
# Coverage of the explicit verifier bit list

The physical source-paid row printers enumerate the three fixed
sectors and then the width-dependent stack cells. Every public bit
appears in that list, independently of the old width-specific
`Fintype.equivFin` choice.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalExplicitBitList

open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.BooleanExpression

theorem mem_bitList
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex tm width) :
    bit ∈ bitList tm palette width := by
  unfold bitList
  cases bit with
  | inl label =>
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨label, List.mem_ofFn.mpr
        ⟨palette.label label, by simp⟩, rfl⟩
  | inr other =>
      cases other with
      | inl state =>
          apply List.mem_append_left
          apply List.mem_append_right
          apply List.mem_map.mpr
          exact ⟨state, List.mem_ofFn.mpr
            ⟨palette.state state, by simp⟩, rfl⟩
      | inr triple =>
          rcases triple with ⟨k, slot, candidate⟩
          apply List.mem_append_right
          apply List.mem_flatten.mpr
          refine ⟨(cellKinds tm palette).map
            (fun cell => Sum.inr (Sum.inr
              ⟨cell.1, slot, cell.2⟩)), ?_, ?_⟩
          · exact List.mem_ofFn.mpr ⟨slot, rfl⟩
          · apply List.mem_map.mpr
            exact ⟨⟨k, candidate⟩, List.mem_ofFn.mpr
              ⟨palette.cell ⟨k, candidate⟩, by simp⟩, rfl⟩

/-- Conjunction over the explicit physical order tests exactly every
semantic row bit. Repetition or a particular order is irrelevant to
this equivalence. -/
theorem bigAnd_eval_true_iff
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width inputs : ℕ)
    (terms : Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex tm width →
      BooleanExpression inputs)
    (value : Fin inputs → Bool) :
    (bigAnd ((bitList tm palette width).map terms)).eval value = true ↔
      ∀ bit, (terms bit).eval value = true := by
  rw [BooleanExpression.bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    exact hall (terms bit)
      (List.mem_map.mpr ⟨bit, mem_bitList tm palette width bit, rfl⟩)
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    exact hall bit

/-- The physical enumeration and the canonical `Fin` enumeration
have identical conjunction semantics on every Boolean assignment. -/
theorem bigAnd_eval_eq_palette
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width inputs : ℕ)
    (terms : Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex tm width →
      BooleanExpression inputs)
    (value : Fin inputs → Bool) :
    (bigAnd ((bitList tm palette width).map terms)).eval value =
      (bigAnd ((palette.bitList width).map terms)).eval value := by
  apply Bool.eq_iff_iff.mpr
  rw [bigAnd_eval_true_iff]
  rw [BooleanExpression.bigAnd_eval_true_iff]
  constructor
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    exact hall bit
  · intro hall bit
    exact hall (terms bit)
      (List.mem_map.mpr
        ⟨bit, palette.mem_bitList width bit, rfl⟩)

end Undec.Core.Holant.Problem.VerifierCanonicalExplicitBitList
