module

public import Undec.Network.FiveValuePalette
public import Undec.Network.TileAlgorithm
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold

/-! A costed structural factor program for the five-value Fourier lettering. -/

@[expose] public section

namespace Undec.FiveValues

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting (constantLookup wordsEncoding)

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

private abbrev Block := Fourier.Blocks 2 3

/-- Each surviving block tracks the sum of the indices seen so far. -/
private abbrev FactorState := Option (ZMod 2) × Option (ZMod 3)

private def initialState : FactorState := (some 0, some 0)

private def update (st : FactorState) : Block → FactorState
  | .inl a => (st.1.map (· + a), none)
  | .inr b => (none, st.2.map (· + b))

private theorem final_left (st : FactorState) (word : List Block) :
    (word.foldl update st).1 =
      if ∀ x ∈ word, x.isLeft then st.1.map (· + (word.map Fourier.leftIndex).sum) else none := by
  induction word generalizing st with
  | nil => simp
  | cons x word ih =>
    rw [List.foldl_cons, ih]
    cases x <;> simp [update, Fourier.leftIndex, Option.map_map, Function.comp_def, add_assoc]

private theorem final_right (st : FactorState) (word : List Block) :
    (word.foldl update st).2 =
      if ∀ x ∈ word, x.isRight then st.2.map (· + (word.map Fourier.rightIndex).sum) else none := by
  induction word generalizing st with
  | nil => simp
  | cons x word ih =>
    rw [List.foldl_cons, ih]
    cases x <;> simp [update, Fourier.rightIndex, Option.map_map, Function.comp_def, add_assoc]

private def stateEncoding : BitEncoding FactorState :=
  prodBitEncoding (optionBitEncoding (finBitEncoding 2)) (optionBitEncoding (finBitEncoding 3))

noncomputable section

/-- The finite weight vocabulary for an all-equalities structural side and unit-weight tiles. -/
def structuralWeights (P : Presentation 5) : Finset P.K := by
  classical
  exact {0, 1, 2, 3, 5}

theorem structuralWeights_zero (P : Presentation 5) : (0 : P.K) ∈ structuralWeights P := by
  simp [structuralWeights]

theorem structuralWeights_one (P : Presentation 5) : (1 : P.K) ∈ structuralWeights P := by
  simp [structuralWeights]

private def weightOfState (P : Presentation 5) (st : FactorState) :
    Bridge.FiniteWeight P.toHolant (structuralWeights P) :=
  ⟨if st.1 = some 0 then if st.2 = some 0 then 5 else 2 else if st.2 = some 0 then 3 else 0, by
    split_ifs <;> simp [structuralWeights]⟩

private theorem weightOfState_value (P : Presentation 5) (st : FactorState) :
    P.intoQbar (weightOfState P st).val =
      (if st.1 = some 0 then 2 else 0) + (if st.2 = some 0 then 3 else 0) := by
  unfold weightOfState
  split_ifs <;> norm_num [map_ofNat]

private def decodeLetter : Program ℕ (Fin 5) natBitEncoding (finBitEncoding 5) :=
  constantLookup (finBitEncoding 5) 0 [0, 1, 2, 3, 4]

@[simp] private theorem decodeLetter_val (i : Fin 5) : decodeLetter.run i.val = i := by
  fin_cases i <;> rfl

private def updateProgram : Program (FactorState × Fin 5) FactorState
    (prodBitEncoding stateEncoding (finBitEncoding 5)) stateEncoding :=
  ofFiniteDomain (prodBitEncoding stateEncoding (finBitEncoding 5)) stateEncoding
    (fun p => update p.1 ((Fourier.blockNumber 2 3).symm p.2))

private def stateBound : ℕ := Finset.univ.sup stateEncoding.size

private theorem updateProgram_intermediateSize :
    IntermediateStateSizeBound stateEncoding (finBitEncoding 5) updateProgram.run
      (monomialMajorant stateBound 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant_eval, pow_zero, mul_one]
  exact Finset.le_sup (f := stateEncoding.size) (Finset.mem_univ _)

/-- Compute the exact structural weight by a constant-state fold of the port letters. -/
@[no_expose] def structuralProgram (P : Presentation 5) : Program FlatRow
    (Bridge.FiniteWeight P.toHolant (structuralWeights P)) flatRowEncoding
    (Bridge.finiteWeightEncoding P.toHolant (structuralWeights P)) :=
  let ports := (mapFramedList decodeLetter).comp (projectSecond natBitEncoding wordsEncoding)
  let initial := constant flatRowEncoding stateEncoding initialState
  let scan := threadedListFold stateEncoding (finBitEncoding 5) updateProgram stateBound 0 updateProgram_intermediateSize
  let finish := ofFiniteDomain stateEncoding (Bridge.finiteWeightEncoding P.toHolant (structuralWeights P))
    (weightOfState P)
  (finish.comp scan).comp (initial.fanout ports)

private theorem structuralProgram_run (P : Presentation 5) (label : ℕ) (ports : List ℕ) :
    (structuralProgram P).run (label, ports) =
      weightOfState P ((ports.map fun i => (Fourier.blockNumber 2 3).symm (decodeLetter.run i)).foldl update initialState) := by
  change weightOfState P ((ports.map decodeLetter.run).foldl
    (fun st i => update st ((Fourier.blockNumber 2 3).symm i)) initialState) = _
  rw [List.foldl_map, List.foldl_map]

/-- The local program gives the structural tensor value for any choice of the degree homomorphisms. -/
theorem structuralProgram_correct {Γ : Type} [Group Γ] (P : Presentation 5) (ω : Qbar)
    (hω : IsPrimitiveRoot ω 3) (first : Multiplicative (ZMod 2) →* Γ)
    (second : Multiplicative (ZMod 3) →* Γ)
    (right : P.denotation.right = []) (e : ℕ) (row : Row e) (valid : row.ValidStructural P.denotation)
    (a : Fin e → Fin 5) :
    let L := Fourier.lettering (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω first second
    P.intoQbar ((structuralProgram P).run (row.label, row.ports.map fun j => (a j).val)).val =
      (row.structuralTensor P.denotation).onLetters (fun j => L.letter (row.onPorts a j)) := by
  intro L
  have equalityRow : P.denotation.equalities = true ∧ row.label = P.denotation.right.length ∧ row.ports ≠ [] := by
    rcases valid with listed | equalityRow
    · simp [Row.Valid, right] at listed
    · exact equalityRow
  let word := List.ofFn fun i => (Fourier.blockNumber 2 3).symm (row.onPorts a i)
  have same : ((row.ports.map fun j => (a j).val).map
      fun i => (Fourier.blockNumber 2 3).symm (decodeLetter.run i)) = word := by
    simp only [word, Row.onPorts, List.map_map, Function.comp_def, decodeLetter_val]
    change _ = List.ofFn ((fun j => (Fourier.blockNumber 2 3).symm (a j)) ∘ row.ports.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [structuralProgram_run, weightOfState_value, same, final_left, final_right]
  have rowValue := Fourier.equality_value (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω first second
    (List.length_pos_iff.mpr equalityRow.2.2) (row.onPorts a)
  have onEquality : (row.structuralTensor P.denotation).onLetters (fun j => L.letter (row.onPorts a j)) =
      (equality Qbar 5 row.ports.length).onLetters (fun j => L.letter (row.onPorts a j)) := by
    have mode : P.denotation.equalities = true ∧ row.label = P.denotation.right.length :=
      ⟨equalityRow.1, equalityRow.2.1⟩
    simp only [Row.structuralTensor, Signature.onLetters, ite_eq_left mode]
    rfl
  rw [onEquality]
  change _ = (equality Qbar 5 row.ports.length).onLetters (fun j =>
    (Fourier.lettering (-1) ω _ hω first second).letter (row.onPorts a j))
  refine Eq.trans ?_ rowValue.symm
  change _ = (if (∀ b ∈ word, b.isLeft) ∧ (word.map Fourier.leftIndex).sum = 0 then (2 : Qbar) else 0) +
    (if (∀ b ∈ word, b.isRight) ∧ (word.map Fourier.rightIndex).sum = 0 then (3 : Qbar) else 0)
  simp [initialState, ite_and]

end

end Undec.FiveValues
