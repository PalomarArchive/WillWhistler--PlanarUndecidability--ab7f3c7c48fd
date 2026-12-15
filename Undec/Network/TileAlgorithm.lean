module

public import Undec.Network.TileRouting
public import Undec.Network.TileEvaluation
public import Undec.Network.Coefficients
public import Undec.Core.Holant.Bridge.CertifiedFiniteProduct
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-! A standard TM2 evaluator for networks of tiles and vanishing switches. -/

@[expose] public section

namespace Undec.TileAlgorithm

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

variable {q : ℕ} {Γ : Type} {P : Presentation q} {L : Lettering q Γ} {selected : ℕ → Bool}

/-- Finite label tables on the left and a local, costed structural evaluator.
The switch labels are assigned zero. -/
structure Data (P : Presentation q) (L : Lettering q Γ) (selected : ℕ → Bool) where
  weights : Finset P.K
  zero_mem : (0 : P.K) ∈ weights
  words : List (List ℕ)
  scalars : List (Bridge.FiniteWeight P.toHolant weights)
  right : Program FlatRow (Bridge.FiniteWeight P.toHolant weights)
    flatRowEncoding (Bridge.finiteWeightEncoding P.toHolant weights)
  switch_zero : ∀ label, selected label → (scalars[label]?.getD ⟨0, zero_mem⟩).val = 0
  tile : ∀ j : Fin P.denotation.left.length, ¬selected j.val →
    ∃ certificate : L.TileCertificate (P.denotation.left.get j),
      words[j.val]?.getD [] = List.ofFn (fun i => (certificate.letters i).val) ∧
      P.intoQbar (scalars[j.val]?.getD ⟨0, zero_mem⟩).val = certificate.scalar
  right_correct : ∀ (e : ℕ) (r : Row e), r.ValidStructural P.denotation →
    ∀ a : Fin e → Fin q,
      P.intoQbar (right.run (r.label, r.ports.map fun j => (a j).val)).val =
        (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j))

namespace Data

variable (data : Data P L selected)

abbrev Weight := Bridge.FiniteWeight P.toHolant data.weights

noncomputable def weightEncoding : BitEncoding data.Weight := Bridge.finiteWeightEncoding P.toHolant data.weights

def leftValue (label : ℕ) : data.Weight := data.scalars[label]?.getD ⟨0, data.zero_mem⟩

noncomputable def readLeftWeights :
    Program (List FlatRow) (List data.Weight) (listBitEncoding flatRowEncoding)
      (listBitEncoding data.weightEncoding) :=
  mapFramedList ((constantLookup data.weightEncoding ⟨0, data.zero_mem⟩ data.scalars).comp
    (projectFirst natBitEncoding wordsEncoding))

noncomputable def readWeights :
    Program (List FlatRow × List FlatRow) (List data.Weight) flatSidesEncoding
      (listBitEncoding data.weightEncoding) :=
  let left := data.readLeftWeights.comp (projectFirst (listBitEncoding flatRowEncoding) (listBitEncoding flatRowEncoding))
  let right := (mapFramedList data.right).comp (readStructural data.words)
  (appendFramedList data.weightEncoding).comp (left.fanout right)

/-- Decode, collect both lists of factors, and multiply them with the
bounded finite-vocabulary fold. -/
noncomputable def evaluator : Program (PlaneInput P) P.K (inputBits P) (Bridge.valueBitEncoding P.toHolant) :=
  ((Bridge.certifiedFiniteListProductProgram P.toHolant data.weights).comp data.readWeights).comp
    (flatRows.comp (readCode P))

private theorem evaluator_run (input : PlaneInput P) :
    data.evaluator.run input =
      (input.val.left.map fun row => (data.leftValue row.label).val).prod *
      (((readStructural data.words).run (flatRows.run input.val.toHolant)).map
        (fun row => (data.right.run row).val)).prod := by
  let sides := flatRows.run input.val.toHolant
  change (Bridge.certifiedFiniteListProductProgram P.toHolant data.weights).run (data.readWeights.run sides) = _
  rw [Bridge.certifiedFiniteListProductProgram_run]
  have shape : data.readWeights.run sides =
      (input.val.left.map fun row => data.leftValue row.label) ++
        ((readStructural data.words).run sides).map data.right.run := by
    change (((input.val.left.map Row.toHolant).map flattenRow).map
      (fun row => data.leftValue row.1)) ++
      ((readStructural data.words).run sides).map data.right.run = _
    simp only [List.map_map, Function.comp_def, flattenRow, Row.toHolant]
  rw [shape, List.map_append, List.prod_append, List.map_map, List.map_map]
  rfl

private theorem row_tile {e : ℕ} (r : Row e) (valid : r.Valid P.denotation.left)
    (active : ¬selected r.label) :
    ∃ certificate : L.TileCertificate (r.listedTensor P.denotation.left),
      data.words[r.label]?.getD [] = List.ofFn (fun i => (certificate.letters i).val) ∧
      P.intoQbar (data.leftValue r.label).val = certificate.scalar := by
  obtain ⟨label, arity⟩ := valid
  let j : Fin P.denotation.left.length := ⟨r.label, label⟩
  let legal (S : Signature Qbar q) := ∃ T : L.TileCertificate S,
    data.words[r.label]?.getD [] = List.ofFn (fun i => (T.letters i).val) ∧
    P.intoQbar (data.leftValue r.label).val = T.scalar
  change legal (r.listedTensor P.denotation.left)
  rw [r.listedTensor_eq P.denotation.left label arity]
  exact data.tile j active

/-- The machine is correct on all closed, well-formed planar inputs, including
isolated nullary vertices and implicit equalities. -/
theorem evaluator_correct (inert : P.denotation.Inert selected) (input : PlaneInput P) :
    data.evaluator.run input = holant P.palette input.val := by
  classical
  let c := input.val
  have network : c.IsNetwork P.denotation :=
    (Code.isNetwork_map_iff P.intoQbar P.palette c).mpr input.property
  have embed : P.intoQbar (holant P.palette c) = holant P.denotation c :=
    (holant_map P.intoQbar P.palette c).symm
  rw [data.evaluator_run]
  by_cases switch : ∃ r ∈ c.left, selected r.label
  · obtain ⟨r, hr, hs⟩ := switch
    have hz : holant P.denotation c = 0 := inert.vanishes r.label hs c network ⟨r, hr, rfl⟩
    have resultZero : holant P.palette c = 0 := by
      apply P.intoQbar.injective
      rw [embed, hz, map_zero]
    have prodZero : (c.left.map fun row => (data.leftValue row.label).val).prod = 0 :=
      List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨r, hr, data.switch_zero r.label hs⟩)
    change _ * _ = holant P.palette c
    rw [prodZero, zero_mul, resultZero]
  · have row (i : Fin c.left.length) : ∃ cert : L.TileCertificate ((c.left.get i).listedTensor P.denotation.left),
        data.words[(c.left.get i).label]?.getD [] = List.ofFn (fun j => (cert.letters j).val) ∧
        P.intoQbar (data.leftValue (c.left.get i).label).val = cert.scalar :=
      data.row_tile (c.left.get i) (network.2.1.1 _ (List.get_mem _ _))
        (fun yes => switch ⟨_, List.get_mem _ _, yes⟩)
    choose cert words scale using row
    let a := c.tileAssignment L P.denotation network.2.1 network.1 cert
    have prescribed (r : Row c.edgeCount) (hr : r ∈ c.left) :
        data.words[r.label]?.getD [] = List.ofFn (fun j => (r.onPorts a j).val) := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      rw [c.tileAssignment_onPorts L P.denotation network.2.1 network.1 cert i]
      exact words i
    have right := readStructural_of_assignment P.denotation c network.2.1 network.1 data.words a prescribed
    apply P.intoQbar.injective
    change P.intoQbar ((c.left.map fun r => (data.leftValue r.label).val).prod *
      (((readStructural data.words).run (flatRows.run c.toHolant)).map
        (fun row => (data.right.run row).val)).prod) = P.intoQbar (holant P.palette c)
    rw [right, embed, c.holant_eq_tileProduct L P.denotation network.2.1 network.1 cert, map_mul]
    simp only [map_list_prod, List.map_map, Function.comp_def]
    congr 1
    · rw [← Fin.prod_univ_fun_getElem c.left (fun r => P.intoQbar (data.leftValue r.label).val)]
      exact Finset.prod_congr rfl fun i _ => scale i
    · congr 1
      exact List.map_congr_left fun r hr => data.right_correct _ r (network.2.1.2.1 r hr) a

include data in
/-- The tile algorithm supplies a polynomial-time witness under the public
input and output alphabets. -/
theorem hasPolynomialTimeAlgorithm (inert : P.denotation.Inert selected) : HasPolynomialTimeAlgorithm P := by
  let correct := data.evaluator.transport (fun input => holant P.palette input.val) (data.evaluator_correct inert)
  have fromPublic : Nonempty (Turing.TM2ComputableInPolyTime (encodePlaneInput P)
      (inputBits P).encode (id : PlaneInput P → PlaneInput P)) :=
    ⟨Bridge.AlphabetMachine.bitizeOutputWitness (encodePlaneInput P) (encodePlaneInput_injective P)⟩
  have toPublic : Nonempty (Turing.TM2ComputableInPolyTime (Bridge.valueBitEncoding P.toHolant).encode
      (encodeValue P) (id : P.K → P.K)) :=
    ⟨Bridge.AlphabetDecodeMachine.unbitizeInputWitness (encodeValue P) (encodeValue_injective P)⟩
  change Nonempty (Turing.TM2ComputableInPolyTime (encodePlaneInput P) (encodeValue P)
    (id ∘ (correct.run ∘ id)))
  exact TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses fromPublic correct.polytime) toPublic

end Data

end Undec.TileAlgorithm
