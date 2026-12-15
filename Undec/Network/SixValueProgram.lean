module

public import Undec.Network.SixValueLettering
public import Undec.Network.EqualityTameness
public import Undec.Network.TilePrograms
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold

/-! Constant-state evaluation of equalities in the six-value character basis. -/

@[expose] public section

namespace Undec.SixValues

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting (constantLookup wordsEncoding)

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

private def factorEncoding : BitEncoding Factor := optionBitEncoding (optionBitEncoding (finBitEncoding 6))

noncomputable section

/-- The structural weight vocabulary, including the unit tile weights. -/
def weights (P : Presentation 6) : Finset P.K := by
  classical
  exact {0, 1, 2, 6}

theorem zero_mem (P : Presentation 6) : (0 : P.K) ∈ weights P := by simp [weights]
theorem one_mem (P : Presentation 6) : (1 : P.K) ∈ weights P := by simp [weights]

private def weight (P : Presentation 6) (st : Factor) : Bridge.FiniteWeight P.toHolant (weights P) :=
  ⟨factorWeight st, by
    rcases st with _ | (_ | i)
    · simp [weights, factorWeight]
    · simp [weights, factorWeight]
    · by_cases h : odd i <;> simp [weights, factorWeight, h]⟩

private def decodeLetter : Program ℕ (Fin 6) natBitEncoding (finBitEncoding 6) :=
  constantLookup (finBitEncoding 6) 0 [0, 1, 2, 3, 4, 5]

@[simp] private theorem decodeLetter_val (i : Fin 6) : decodeLetter.run i.val = i := by
  fin_cases i <;> rfl

private def updateProgram : Program (Factor × Fin 6) Factor
    (prodBitEncoding factorEncoding (finBitEncoding 6)) factorEncoding :=
  ofFiniteDomain (prodBitEncoding factorEncoding (finBitEncoding 6)) factorEncoding (fun p => update p.1 p.2)

private def stateBound : ℕ := Finset.univ.sup factorEncoding.size

private theorem updateProgram_intermediateSize :
    IntermediateStateSizeBound factorEncoding (finBitEncoding 6) updateProgram.run
      (monomialMajorant stateBound 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant_eval, pow_zero, mul_one]
  exact Finset.le_sup (f := factorEncoding.size) (Finset.mem_univ _)

/-- Evaluate an equality row by multiplying the letters as it scans the ports. -/
@[no_expose] def structuralProgram (P : Presentation 6) : Program FlatRow
    (Bridge.FiniteWeight P.toHolant (weights P)) flatRowEncoding
    (Bridge.finiteWeightEncoding P.toHolant (weights P)) :=
  let ports := (mapFramedList decodeLetter).comp (projectSecond natBitEncoding wordsEncoding)
  let initial := constant flatRowEncoding factorEncoding none
  let scan := threadedListFold factorEncoding (finBitEncoding 6) updateProgram stateBound 0
    updateProgram_intermediateSize
  let finish := ofFiniteDomain factorEncoding (Bridge.finiteWeightEncoding P.toHolant (weights P)) (weight P)
  (finish.comp scan).comp (initial.fanout ports)

/-- Correctness at each valid structural row of the all-equalities presentation. -/
theorem structuralProgram_correct {Γ : Type} [Group Γ] (P : Presentation 6) (degrees : Fin 3 → Γ)
    (right : P.denotation.right = []) (e : ℕ) (row : Row e) (valid : row.ValidStructural P.denotation)
    (a : Fin e → Fin 6) :
    P.intoQbar ((structuralProgram P).run (row.label, row.ports.map fun j => (a j).val)).val =
      (row.structuralTensor P.denotation).onLetters (fun j => (lettering degrees).letter (row.onPorts a j)) := by
  have equalityRow : P.denotation.equalities = true ∧ row.label = P.denotation.right.length ∧ row.ports ≠ [] := by
    rcases valid with listed | equalityRow
    · simp [Row.Valid, right] at listed
    · exact equalityRow
  let word := List.ofFn (row.onPorts a)
  have same : ((row.ports.map fun j => (a j).val).map decodeLetter.run) = word := by
    simp only [word, Row.onPorts, List.map_map, Function.comp_def, decodeLetter_val]
    change row.ports.map a = List.ofFn (a ∘ row.ports.get)
    rw [← List.map_ofFn, List.ofFn_get]
  have mode : P.denotation.equalities = true ∧ row.label = P.denotation.right.length :=
    ⟨equalityRow.1, equalityRow.2.1⟩
  have onEquality : (row.structuralTensor P.denotation).onLetters (fun j => (lettering degrees).letter (row.onPorts a j)) =
      (equality Qbar 6 row.ports.length).onLetters (fun j => (lettering degrees).letter (row.onPorts a j)) := by
    simp only [Row.structuralTensor, Signature.onLetters, ite_eq_left mode]
    rfl
  change P.intoQbar (weight P (((row.ports.map fun j => (a j).val).map decodeLetter.run).foldl update none)).val = _
  rw [same, onEquality]
  exact (map_natCast P.intoQbar _).trans
    (equality_value degrees (List.length_pos_iff.mpr equalityRow.2.2) (row.onPorts a)).symm

/-- Pinned equalities have a finite factor library in the six-value basis. -/
theorem lettering_tame {Γ : Type} [Group Γ] (degrees : Fin 3 → Γ) (p : Palette Qbar 6)
    (right : p.right = []) (mode : p.equalities = true) : (lettering degrees).Tame p := by
  refine (lettering degrees).tame_of_finite_equality_products (factorValue Qbar) (fun word => ?_) p right mode
  refine ⟨word.foldl update none, fun x => ?_⟩
  rw [factorValue_fold]
  simp only [factorValue, one_mul, lettering]

end

end Undec.SixValues
