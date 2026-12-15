module

public import Undec.Core.Holant.Bridge.GadgetGuardedFoldMachine
public import Undec.Core.Holant.Bridge.CertifiedPaletteProduct

/-!
# Products from an arbitrary fixed finite field vocabulary

The fixed-palette product fold is useful for vertex weights, but gadget
correction factors belong to a different finite set. This module uses the
same certified-list pattern with any fixed finite set of field elements,
the challenge's public value encoding, and its bitized multiplication TM2.
The certificate list makes the bound valid for every initial fold state.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Encoding

noncomputable section

/-- One element of a chosen finite field vocabulary. -/
abbrev FiniteWeight {d : ℕ} (P : Presentation d)
    (weights : Finset P.K) := {x : P.K // x ∈ weights}

/-- Erasing the membership proof preserves the public value word. -/
def finiteWeightEncoding {d : ℕ} (P : Presentation d)
    (weights : Finset P.K) : BitEncoding (FiniteWeight P weights) :=
  (valueBitEncoding P).restrict (fun x => x ∈ weights)

/-- A product with a complete finite-vocabulary factor certificate. -/
abbrev FiniteProductState {d : ℕ} (P : Presentation d)
    (weights : Finset P.K) :=
  {p : List (FiniteWeight P weights) × P.K //
    p.2 = (p.1.map Subtype.val).prod}

def finiteProductStateEncoding {d : ℕ} (P : Presentation d)
    (weights : Finset P.K) : BitEncoding (FiniteProductState P weights) :=
  (prodBitEncoding (listBitEncoding (finiteWeightEncoding P weights))
    (valueBitEncoding P)).restrict
      (fun p => p.2 = (p.1.map Subtype.val).prod)

@[simp] theorem finiteProductStateEncoding_size {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (state : FiniteProductState P weights) :
    (finiteProductStateEncoding P weights).size state =
      2 * (listBitEncoding (finiteWeightEncoding P weights)).size
        state.val.1 + 1 + (valueBitEncoding P).size state.val.2 := by
  change (prodBitEncoding
    (listBitEncoding (finiteWeightEncoding P weights))
    (valueBitEncoding P)).size state.val = _
  exact prodBitEncoding_size _ _ _

/-- Append one certified factor and update its exact product. -/
def finiteProductStep {d : ℕ} (P : Presentation d)
    (weights : Finset P.K)
    (input : FiniteProductState P weights × FiniteWeight P weights) :
    FiniteProductState P weights := by
  refine ⟨(input.1.val.1 ++ [input.2],
    input.1.val.2 * input.2.val), ?_⟩
  rw [input.1.property]
  simp [List.map_append, List.prod_append]

@[simp] theorem finiteProductStep_factors {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (input : FiniteProductState P weights × FiniteWeight P weights) :
    (finiteProductStep P weights input).val.1 =
      input.1.val.1 ++ [input.2] := rfl

@[simp] theorem finiteProductStep_value {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (input : FiniteProductState P weights × FiniteWeight P weights) :
    (finiteProductStep P weights input).val.2 =
      input.1.val.2 * input.2.val := rfl

/-- A fold prefix contains exactly its initial certificate and consumed
factors. -/
theorem finiteProductStep_stateAfter_factors {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (initial : FiniteProductState P weights)
    (consumed : List (FiniteWeight P weights)) :
    (stateAfter (finiteProductStep P weights) initial consumed).val.1 =
      initial.val.1 ++ consumed := by
  induction consumed generalizing initial with
  | nil => simp
  | cons entry rest ih =>
      change (stateAfter (finiteProductStep P weights)
        (finiteProductStep P weights (initial, entry)) rest).val.1 = _
      rw [ih]
      simp [List.append_assoc]

/-- A certified product has linear public-value word length in the
number of factors, with a constant fixed by the vocabulary. -/
theorem finiteProductState_value_size_linear {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (state : FiniteProductState P weights) :
    (valueBitEncoding P).size state.val.2 ≤
      (12 * (8 + 28 * P.dimension +
        8 * P.dimension *
          Nat.size (finiteProductHeightBase P weights))) *
            (state.val.1.length + 1) := by
  have hmem : ∀ weight ∈ state.val.1.map Subtype.val,
      weight ∈ weights := by
    intro weight hweight
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hweight
    exact entry.property
  have hcoord := finiteProduct_bitSize_le
    P weights (state.val.1.map Subtype.val) hmem
  rw [←state.property] at hcoord
  have hpublic :=
    valueBitEncoding_size_le_twelve_coordinateRatBitEncoding_size
      P state.val.2
  rw [coordinateRatBitEncoding_eq_bitEncoding] at hpublic
  have hlength : (state.val.1.map Subtype.val).length =
      state.val.1.length := by simp
  rw [hlength] at hcoord
  have hpositive : 1 ≤ state.val.1.length + 1 := by omega
  nlinarith

/-- The generic fold host's prefix invariant holds for every initial
certified state and every input factor list. -/
theorem finiteProductStep_prefixBound {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    IntermediateStateSizeBound
      (finiteProductStateEncoding P weights)
      (finiteWeightEncoding P weights)
      (finiteProductStep P weights)
      (monomialMajorant
        (2 * (12 * (8 + 28 * P.dimension +
          8 * P.dimension *
            Nat.size (finiteProductHeightBase P weights))) + 5) 1) := by
  intro initial entries consumed remaining hsplit
  let W := finiteWeightEncoding P weights
  let C := 12 * (8 + 28 * P.dimension +
    8 * P.dimension * Nat.size (finiteProductHeightBase P weights))
  let inputSize :=
    (inputEncoding (finiteProductStateEncoding P weights) W).size
      (initial, entries)
  let state := stateAfter (finiteProductStep P weights) initial consumed
  have hcert : state.val.1 = initial.val.1 ++ consumed :=
    finiteProductStep_stateAfter_factors P weights initial consumed
  have hconsumed :
      (listBitEncoding W).size consumed ≤
        (listBitEncoding W).size entries := by
    rw [hsplit]
    simpa using listBitEncoding_size_take_le W
      (consumed ++ remaining) consumed.length
  have hcertsize :
      (listBitEncoding W).size state.val.1 ≤
        (listBitEncoding W).size initial.val.1 +
          (listBitEncoding W).size entries := by
    calc
      (listBitEncoding W).size state.val.1 =
          (listBitEncoding W).size (initial.val.1 ++ consumed) := by
        rw [hcert]
      _ ≤ (listBitEncoding W).size initial.val.1 +
          (listBitEncoding W).size consumed := by
        have h := listBitEncoding_size_append W initial.val.1 consumed
        omega
      _ ≤ (listBitEncoding W).size initial.val.1 +
          (listBitEncoding W).size entries :=
        Nat.add_le_add_left hconsumed _
  have hinitCert :
      (listBitEncoding W).size initial.val.1 ≤ inputSize := by
    change (listBitEncoding W).size initial.val.1 ≤
      (prodBitEncoding (finiteProductStateEncoding P weights)
        (listBitEncoding W)).size (initial, entries)
    rw [prodBitEncoding_size, finiteProductStateEncoding_size]
    change (listBitEncoding W).size initial.val.1 ≤
      2 * (2 * (listBitEncoding W).size initial.val.1 + 1 +
        (valueBitEncoding P).size initial.val.2) + 1 +
          (listBitEncoding W).size entries
    omega
  have hentries :
      (listBitEncoding W).size entries ≤ inputSize := by
    change (listBitEncoding W).size entries ≤
      (prodBitEncoding (finiteProductStateEncoding P weights)
        (listBitEncoding W)).size (initial, entries)
    rw [prodBitEncoding_size]
    change (listBitEncoding W).size entries ≤
      2 * (finiteProductStateEncoding P weights).size initial + 1 +
        (listBitEncoding W).size entries
    omega
  have hlenInitial := length_le_listBitEncodingSize W initial.val.1
  have hlenConsumed := length_le_listBitEncodingSize W consumed
  have hlen : state.val.1.length + 1 ≤
      2 * inputSize + 1 := by
    rw [hcert, List.length_append]
    omega
  have hvalue := finiteProductState_value_size_linear P weights state
  have hvalue' :
      (valueBitEncoding P).size state.val.2 ≤
        C * (2 * inputSize + 1) :=
    hvalue.trans (Nat.mul_le_mul_left C hlen)
  have hstateSize := finiteProductStateEncoding_size P weights state
  change (finiteProductStateEncoding P weights).size state ≤ _
  rw [monomialMajorant_eval, pow_one]
  rw [hstateSize]
  change
    2 * (listBitEncoding W).size state.val.1 + 1 +
      (valueBitEncoding P).size state.val.2 ≤
        (2 * C + 5) * (inputSize + 1)
  have hcertUp :
      (listBitEncoding W).size state.val.1 ≤ 2 * inputSize := by
    omega
  calc
    2 * (listBitEncoding W).size state.val.1 + 1 +
        (valueBitEncoding P).size state.val.2 ≤
      4 * inputSize + 1 + C * (2 * inputSize + 1) := by omega
    _ ≤ (2 * C + 5) * (inputSize + 1) := by nlinarith

/-- Remove a fixed-vocabulary membership certificate without changing
the value's public encoded word. -/
def eraseFiniteWeightProgram {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program (FiniteWeight P weights) P.K
      (finiteWeightEncoding P weights) (valueBitEncoding P) := by
  let raw := Program.identity (valueBitEncoding P)
  refine {
    run := Subtype.val
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · exact PolytimeComputable.transport_encoding
      Subtype.val Subtype.val
      (fun _ => rfl) (fun _ => rfl) raw.polytime

/-- The raw client appends a certified factor and multiplies by its
underlying exact field value. -/
def rawFiniteProductStepProgram {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program
      ((List (FiniteWeight P weights) × P.K) × FiniteWeight P weights)
      (List (FiniteWeight P weights) × P.K)
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding (finiteWeightEncoding P weights))
          (valueBitEncoding P))
        (finiteWeightEncoding P weights))
      (prodBitEncoding
        (listBitEncoding (finiteWeightEncoding P weights))
        (valueBitEncoding P)) := by
  let W := finiteWeightEncoding P weights
  let L := listBitEncoding W
  let S := prodBitEncoding L (valueBitEncoding P)
  let first : Program ((List (FiniteWeight P weights) × P.K) ×
      FiniteWeight P weights) (List (FiniteWeight P weights) × P.K)
      (prodBitEncoding S W) S := projectFirst S W
  let certificate : Program _ _ (prodBitEncoding S W) L :=
    (projectFirst L (valueBitEncoding P)).comp first
  let value : Program _ _ (prodBitEncoding S W) (valueBitEncoding P) :=
    (projectSecond L (valueBitEncoding P)).comp first
  let entry : Program _ _ (prodBitEncoding S W) W :=
    projectSecond S W
  let updatedCertificate : Program _ _ (prodBitEncoding S W) L :=
    (appendFramedList W).comp
      (certificate.fanout ((singletonFramedList W).comp entry))
  let updatedValue : Program _ _ (prodBitEncoding S W)
      (valueBitEncoding P) :=
    (bitizedFieldMultiplicationProgram P).comp
      (value.fanout ((eraseFiniteWeightProgram P weights).comp entry))
  exact (updatedCertificate.fanout updatedValue).transport
    (fun input =>
      (input.1.1 ++ [input.2], input.1.2 * input.2.val))
    (fun _ => rfl)

@[simp] theorem rawFiniteProductStepProgram_run {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (input : (List (FiniteWeight P weights) × P.K) ×
      FiniteWeight P weights) :
    (rawFiniteProductStepProgram P weights).run input =
      (input.1.1 ++ [input.2], input.1.2 * input.2.val) :=
  rfl

/-- The raw client transported to proof-carrying product states. -/
def finiteProductStepProgram {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program
      (FiniteProductState P weights × FiniteWeight P weights)
      (FiniteProductState P weights)
      (stepInputEncoding
        (finiteProductStateEncoding P weights)
        (finiteWeightEncoding P weights))
      (finiteProductStateEncoding P weights) := by
  let raw := rawFiniteProductStepProgram P weights
  let inputMap : FiniteProductState P weights × FiniteWeight P weights →
      (List (FiniteWeight P weights) × P.K) ×
        FiniteWeight P weights :=
    fun input => (input.1.val, input.2)
  refine {
    run := finiteProductStep P weights
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      inputMap (finiteProductStep P weights)
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · exact PolytimeComputable.transport_encoding
      inputMap (finiteProductStep P weights)
      (fun _ => rfl) (fun _ => rfl) raw.polytime

/-- A standard polynomial-time TM2 folds any framed list of members of
the chosen finite vocabulary. -/
def certifiedFiniteProductFold {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program
      (FiniteProductState P weights × List (FiniteWeight P weights))
      (FiniteProductState P weights)
      (inputEncoding
        (finiteProductStateEncoding P weights)
        (finiteWeightEncoding P weights))
      (finiteProductStateEncoding P weights) :=
  threadedListFold
    (finiteProductStateEncoding P weights)
    (finiteWeightEncoding P weights)
    (finiteProductStepProgram P weights)
    (2 * (12 * (8 + 28 * P.dimension +
      8 * P.dimension *
        Nat.size (finiteProductHeightBase P weights))) + 5) 1
    (finiteProductStep_prefixBound P weights)

/-- The empty product has a certificate and value one. -/
def emptyFiniteProductState {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    FiniteProductState P weights :=
  ⟨([], 1), by simp⟩

/-- Extract the product value from its certified fold state. -/
def finiteProductValueProgram {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program (FiniteProductState P weights) P.K
      (finiteProductStateEncoding P weights)
      (valueBitEncoding P) := by
  let raw := projectSecond
    (listBitEncoding (finiteWeightEncoding P weights))
    (valueBitEncoding P)
  let inputMap : FiniteProductState P weights →
      List (FiniteWeight P weights) × P.K := Subtype.val
  have hinput (state : FiniteProductState P weights) :
      (prodBitEncoding
        (listBitEncoding (finiteWeightEncoding P weights))
        (valueBitEncoding P)).encode (inputMap state) =
      (finiteProductStateEncoding P weights).encode state := rfl
  have houtput (state : FiniteProductState P weights) :
      (valueBitEncoding P).encode (raw.run (inputMap state)) =
      (valueBitEncoding P).encode state.val.2 := rfl
  refine {
    run := fun state => state.val.2
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      inputMap (fun state => state.val.2)
      hinput houtput raw.outputSize
  · exact PolytimeComputable.transport_encoding
      inputMap (fun state => state.val.2)
      hinput houtput raw.polytime

/-- Product of a complete framed factor list, computed by the standard
threaded host with the certificate retained during the computation. -/
def certifiedFiniteListProductProgram {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    Program (List (FiniteWeight P weights)) P.K
      (listBitEncoding (finiteWeightEncoding P weights))
      (valueBitEncoding P) := by
  let W := finiteWeightEncoding P weights
  let L := listBitEncoding W
  let S := finiteProductStateEncoding P weights
  let initial : Program (List (FiniteWeight P weights))
      (FiniteProductState P weights × List (FiniteWeight P weights))
      L (inputEncoding S W) :=
    (constant L S (emptyFiniteProductState P weights)).fanout
      (Program.identity L)
  exact ((finiteProductValueProgram P weights).comp
    ((certifiedFiniteProductFold P weights).comp initial)).transport
      (fun entries => (entries.map Subtype.val).prod)
      (fun entries => by
        have hcertificate :=
          (stateAfter (finiteProductStep P weights)
            (emptyFiniteProductState P weights) entries).property
        change
          (stateAfter (finiteProductStep P weights)
            (emptyFiniteProductState P weights) entries).val.2 =
          (entries.map Subtype.val).prod
        rw [hcertificate,
          finiteProductStep_stateAfter_factors]
        simp [emptyFiniteProductState])

@[simp] theorem certifiedFiniteListProductProgram_run {d : ℕ}
    (P : Presentation d) (weights : Finset P.K)
    (entries : List (FiniteWeight P weights)) :
    (certifiedFiniteListProductProgram P weights).run entries =
      (entries.map Subtype.val).prod := rfl

end

end Undec.Core.Holant.Bridge
