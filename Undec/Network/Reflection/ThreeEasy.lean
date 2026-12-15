module

public import Undec.Network.Reflection.ThreeReadings
public import Undec.Network.Reflection.ThreeWorking
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! The exact polynomial-time evaluator and finite type of the reflected three-value family. -/

@[expose] public section

namespace Undec.Reflection.Three

open SmallPresentationStatements (FP Word)
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform (FlatRow flatRowEncoding)
open TileAlgorithm
open TileRouting (wordsEncoding)

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

private noncomputable def structuralWeights (Q : Presentation 3) : Finset Q.K := by
  classical
  exact {0, 1, 2}

private theorem zero_mem (Q : Presentation 3) : (0 : Q.K) ∈ structuralWeights Q := by
  simp [structuralWeights]

private theorem one_mem (Q : Presentation 3) : (1 : Q.K) ∈ structuralWeights Q := by
  simp [structuralWeights]

private theorem two_mem (Q : Presentation 3) : (2 : Q.K) ∈ structuralWeights Q := by
  simp [structuralWeights]

private noncomputable abbrev StructuralWeight (Q : Presentation 3) :=
  Bridge.FiniteWeight Q.toHolant (structuralWeights Q)

private def pairingWords : List (List ℕ) := [[0, 1], [1, 0], [2, 2]]

private noncomputable def pairingValues (Q : Presentation 3) : List (StructuralWeight Q) :=
  [⟨2, two_mem Q⟩, ⟨2, two_mem Q⟩, ⟨1, one_mem Q⟩]

private noncomputable def structuralProgram (Q : Presentation 3) : Program FlatRow
    (StructuralWeight Q) flatRowEncoding (Bridge.finiteWeightEncoding Q.toHolant (structuralWeights Q)) :=
  let weightEncoding := Bridge.finiteWeightEncoding Q.toHolant (structuralWeights Q)
  let table := constant flatRowEncoding (prodBitEncoding (listBitEncoding wordsEncoding)
    (listBitEncoding weightEncoding)) (pairingWords, pairingValues Q)
  (firstValueForKey wordsEncoding weightEncoding ⟨0, zero_mem Q⟩).comp
    ((projectSecond natBitEncoding wordsEncoding).fanout table)

private theorem structuralProgram_value (Q : Presentation 3) (label : ℕ) (a b : Fin 3) :
    Q.intoQbar ((structuralProgram Q).run (label, [a.val, b.val])).val = pairWeight a b := by
  change Q.intoQbar ((pairingValues Q)[pairingWords.idxOf [a.val, b.val]]?.getD
    ⟨0, zero_mem Q⟩).val = pairWeight a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pairingValues, pairingWords, List.idxOf_cons, pairWeight, ReflectedHNN.threeDual, map_ofNat]

private theorem onLetters_congr {S T : Signature Qbar 3} (h : S = T)
    (letters : Fin S.arity → Fin 3 → Qbar) :
    S.onLetters letters = T.onLetters (letters ∘ Fin.cast (congrArg Signature.arity h).symm) := by
  subst T
  rfl

private theorem structuralProgram_correct {Γ : Type} (Q : Presentation 3)
    (i : Qbar) (sq : i ^ 2 = -1) (degree : Fin 3 → Γ)
    (right : Q.denotation.right = [equality Qbar 3 2]) (finite : Q.denotation.equalities = false)
    (e : ℕ) (r : Row e) (legal : r.ValidStructural Q.denotation) (a : Fin e → Fin 3) :
    Q.intoQbar ((structuralProgram Q).run (r.label, r.ports.map fun j => (a j).val)).val =
      (r.structuralTensor Q.denotation).onLetters (fun j => (lettering i sq degree).letter (r.onPorts a j)) := by
  have hrow : r.label = 0 ∧ r.ports.length = 2 := by
    simpa [Row.ValidStructural, Row.Valid, right, finite, equality] using legal
  rcases r with ⟨label, ports⟩
  obtain ⟨hlabel, harity⟩ := hrow
  change label = 0 at hlabel
  change ports.length = 2 at harity
  subst label
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp harity
  let row : Row e := ⟨0, [p, q]⟩
  have inRange : row.label < Q.denotation.right.length := by simp [row, right]
  have atLabel : Q.denotation.right.get ⟨row.label, inRange⟩ = equality Qbar 3 2 := by
    apply Option.some_injective _
    calc
      some (Q.denotation.right.get ⟨row.label, inRange⟩) = Q.denotation.right[row.label]? :=
        (List.getElem?_eq_getElem inRange).symm
      _ = _ := by simp [right, row]
  have tensor : row.structuralTensor Q.denotation = equality Qbar 3 2 :=
    (row.structuralTensor_eq_listed _ inRange).trans <|
      (row.listedTensor_eq _ inRange (congrArg Signature.arity atLabel).symm).trans atLabel
  let L := lettering i sq degree
  let letters (j : Fin (row.structuralTensor Q.denotation).arity) := L.letter (row.onPorts a j)
  change Q.intoQbar ((structuralProgram Q).run (0, [(a p).val, (a q).val])).val =
    (row.structuralTensor Q.denotation).onLetters letters
  calc
    _ = pairWeight (a p) (a q) := structuralProgram_value Q 0 (a p) (a q)
    _ = (equality Qbar 3 2).onLetters ![L.letter (a p), L.letter (a q)] :=
      (equality_value i sq degree (a p) (a q)).symm
    _ = (row.structuralTensor Q.denotation).onLetters letters := by
      refine (congrArg (equality Qbar 3 2).onLetters ?_).trans (onLetters_congr tensor letters).symm
      funext j
      fin_cases j <;> rfl

variable {n m : ℕ} (i : Qbar) (hiRoot : IsPrimitiveRoot i 4) (P : FP n m)
  (hn : ∀ j, TwoLetters.displayed P j ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

include hn hi hiRoot in
/-- A nontrivial word yields both vanishing statements, an exact algorithm, and finite type. -/
theorem family_easy (w : Word n) (hw : ¬ P.wordProblem w) :
    (family i P w).Vanishes 0 ∧ (family i P w).Vanishes 1 ∧
    (family i P w).PolynomialTime ∧ (family i P w).FiniteType := by
  let Q := workingPresentation i hiRoot P w
  let degree := ReflectedHNN.threeDegree (ThreeInvolutions.PresentationData P hn hi)
  let L := lettering i (fourthRoot_sq i hiRoot) degree
  let S := switchTensor i hiRoot degree w
  let switches := [S, S.reflect]
  let words := backgroundWords P
  have denotation : Q.denotation = family i P w := workingPresentation_denotation i hiRoot P w
  have left : Q.denotation.left = switches ++ words.map (fun word => L.tile word.get) := by
    rw [denotation]
    exact family_left i hiRoot degree P w
  have finite : Q.denotation.equalities = false := denotation.symm ▸ family_finite i P w
  have right : Q.denotation.right = [equality Qbar 3 2] := denotation.symm ▸ family_right i P w
  let data := TileAlgorithm.unitBackground_prefix switches words left (structuralWeights Q)
    (zero_mem Q) (one_mem Q) (structuralProgram Q)
    (structuralProgram_correct Q i (fourthRoot_sq i hiRoot) degree right finite)
  have inert := family_inert i hiRoot P hn hi w hw
  refine ⟨inert.vanishes 0 (by decide), inert.vanishes 1 (by decide), ?_, ?_⟩
  · rw [← denotation]
    exact Q.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm (denotation.symm ▸ inert))
  · have tiled : L.TiledOutside (family i P w) (prefixLabels 2) :=
      denotation ▸ TileAlgorithm.tiledOutside_prefix switches words left
    exact (family i P w).finiteType_of_inert L inert tiled (L.tame_of_finite _ (family_finite i P w))

end Undec.Reflection.Three
