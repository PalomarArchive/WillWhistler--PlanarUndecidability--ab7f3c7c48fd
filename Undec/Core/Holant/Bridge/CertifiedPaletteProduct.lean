module

public import Undec.Core.Holant.Bridge.SmallDomainProductSize
public import Undec.Core.Holant.Encoding.Subtype
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# A globally bounded fold state for products from a fixed palette

The generic threaded-list host demands a size bound for every initial state.
A product alone does not satisfy that bound by the fixed-palette argument,
because its initial value could be arbitrary. The state here carries a list
of palette factors certifying its product. Its encoding pays for that list,
which makes the fixed-palette height argument valid for every state.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Complexity.Structured

noncomputable section

/-- A value from the finite coefficient palette of the presentation. -/
abbrev PaletteWeight {d : ℕ} (P : Presentation d) :=
  {x : P.K // x ∈ P.fieldPaletteValues}

/-- Erasing the membership proof preserves the exact coordinate bits. -/
def paletteWeightEncoding {d : ℕ} (P : Presentation d) :
    BitEncoding (PaletteWeight P) :=
  P.bitEncoding.restrict (fun x => x ∈ P.fieldPaletteValues)

/-- A product together with the complete sequence of palette factors that
certifies its value. -/
abbrev PaletteProductState {d : ℕ} (P : Presentation d) :=
  {p : List (PaletteWeight P) × P.K //
    p.2 = (p.1.map Subtype.val).prod}

/-- The certificate list and product are both physically encoded. -/
def paletteProductStateEncoding {d : ℕ} (P : Presentation d) :
    BitEncoding (PaletteProductState P) :=
  (prodBitEncoding (listBitEncoding (paletteWeightEncoding P))
    P.bitEncoding).restrict
      (fun p => p.2 = (p.1.map Subtype.val).prod)

@[simp] theorem paletteProductStateEncoding_size {d : ℕ}
    (P : Presentation d) (state : PaletteProductState P) :
    (paletteProductStateEncoding P).size state =
      2 * (listBitEncoding (paletteWeightEncoding P)).size
        state.val.1 + 1 + P.bitEncoding.size state.val.2 := by
  change
    (prodBitEncoding (listBitEncoding (paletteWeightEncoding P))
      P.bitEncoding).size state.val = _
  exact prodBitEncoding_size _ _ _

/-- Append one certified factor and update the product. -/
def paletteProductStep {d : ℕ} (P : Presentation d)
    (input : PaletteProductState P × PaletteWeight P) :
    PaletteProductState P := by
  refine ⟨(input.1.val.1 ++ [input.2],
    input.1.val.2 * input.2.val), ?_⟩
  rw [input.1.property]
  simp [List.map_append, List.prod_append]

@[simp] theorem paletteProductStep_factors {d : ℕ}
    (P : Presentation d)
    (input : PaletteProductState P × PaletteWeight P) :
    (paletteProductStep P input).val.1 =
      input.1.val.1 ++ [input.2] := rfl

@[simp] theorem paletteProductStep_value {d : ℕ}
    (P : Presentation d)
    (input : PaletteProductState P × PaletteWeight P) :
    (paletteProductStep P input).val.2 =
      input.1.val.2 * input.2.val := rfl

/-- The certificate after a prefix is the original certificate followed by
exactly that prefix. -/
theorem paletteProductStep_stateAfter_factors {d : ℕ}
    (P : Presentation d) (initial : PaletteProductState P)
    (consumed : List (PaletteWeight P)) :
    (stateAfter (paletteProductStep P) initial consumed).val.1 =
      initial.val.1 ++ consumed := by
  induction consumed generalizing initial with
  | nil => simp
  | cons entry rest ih =>
      change
        (stateAfter (paletteProductStep P)
          (paletteProductStep P (initial, entry)) rest).val.1 = _
      rw [ih]
      simp [List.append_assoc]

/-- The product component of every certified state is a product of palette
weights, including states supplied by callers. -/
theorem paletteProductState_value_size_le {d : ℕ}
    (P : Presentation d) (state : PaletteProductState P) :
    P.bitEncoding.size state.val.2 ≤
      4 * (2 + P.dimension *
        (5 + 2 * ((state.val.1.length + 1) *
          Nat.size P.heightBase + 1))) := by
  rw [state.property]
  have hmem : ∀ weight ∈ state.val.1.map Subtype.val,
      weight ∈ P.fieldPaletteValues := by
    intro weight hweight
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hweight
    exact entry.property
  simpa using fixedPaletteProduct_bitSize_le
    P (state.val.1.map Subtype.val) hmem

/-- One fixed coefficient bounds the product word by the number of
certificate entries, for every certified state. -/
theorem paletteProductState_value_size_linear {d : ℕ}
    (P : Presentation d) (state : PaletteProductState P) :
    P.bitEncoding.size state.val.2 ≤
      (8 + 28 * P.dimension +
        8 * P.dimension * Nat.size P.heightBase) *
          (state.val.1.length + 1) := by
  have h := paletteProductState_value_size_le P state
  have hpositive : 1 ≤ state.val.1.length + 1 := by omega
  nlinarith

/-- The certificate form supplies the generic fold host's size invariant
for every initial state, including arbitrary preexisting products. -/
theorem paletteProductStep_prefixBound {d : ℕ}
    (P : Presentation d) :
    IntermediateStateSizeBound
      (paletteProductStateEncoding P) (paletteWeightEncoding P)
      (paletteProductStep P)
      (monomialMajorant
        (2 * (8 + 28 * P.dimension +
          8 * P.dimension * Nat.size P.heightBase) + 5) 1) := by
  intro initial entries consumed remaining hsplit
  let W := paletteWeightEncoding P
  let C := 8 + 28 * P.dimension +
    8 * P.dimension * Nat.size P.heightBase
  let inputSize :=
    (inputEncoding (paletteProductStateEncoding P) W).size
      (initial, entries)
  let state := stateAfter (paletteProductStep P) initial consumed
  have hcert : state.val.1 = initial.val.1 ++ consumed :=
    paletteProductStep_stateAfter_factors P initial consumed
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
      (prodBitEncoding (paletteProductStateEncoding P)
        (listBitEncoding W)).size (initial, entries)
    rw [prodBitEncoding_size, paletteProductStateEncoding_size]
    change (listBitEncoding W).size initial.val.1 ≤
      2 * (2 * (listBitEncoding W).size initial.val.1 + 1 +
        P.bitEncoding.size initial.val.2) + 1 +
          (listBitEncoding W).size entries
    omega
  have hentries :
      (listBitEncoding W).size entries ≤ inputSize := by
    change (listBitEncoding W).size entries ≤
      (prodBitEncoding (paletteProductStateEncoding P)
        (listBitEncoding W)).size (initial, entries)
    rw [prodBitEncoding_size]
    change (listBitEncoding W).size entries ≤
      2 * (paletteProductStateEncoding P).size initial + 1 +
        (listBitEncoding W).size entries
    omega
  have hlenInitial :=
    length_le_listBitEncodingSize W initial.val.1
  have hlenConsumed :=
    length_le_listBitEncodingSize W consumed
  have hlen : state.val.1.length + 1 ≤
      2 * inputSize + 1 := by
    rw [hcert, List.length_append]
    omega
  have hvalue := paletteProductState_value_size_linear P state
  have hvalue' :
      P.bitEncoding.size state.val.2 ≤
        C * (2 * inputSize + 1) :=
    hvalue.trans (Nat.mul_le_mul_left C hlen)
  have hstateSize := paletteProductStateEncoding_size P state
  change (paletteProductStateEncoding P).size state ≤ _
  rw [monomialMajorant_eval, pow_one]
  rw [hstateSize]
  change
    2 * (listBitEncoding W).size state.val.1 + 1 +
      P.bitEncoding.size state.val.2 ≤
        (2 * C + 5) * (inputSize + 1)
  have hcertUp :
      (listBitEncoding W).size state.val.1 ≤ 2 * inputSize := by
    omega
  have hdouble := Nat.mul_le_mul_left 2 hcertUp
  calc
    2 * (listBitEncoding W).size state.val.1 + 1 +
        P.bitEncoding.size state.val.2 ≤
      4 * inputSize + 1 + C * (2 * inputSize + 1) := by
        omega
    _ ≤ (2 * C + 5) * (inputSize + 1) := by
      nlinarith

/-- Erase a fixed-palette membership certificate without changing its
encoded word. -/
noncomputable def erasePaletteWeightProgram {d : ℕ}
    (P : Presentation d) :
    Program (PaletteWeight P) P.K
      (paletteWeightEncoding P) P.bitEncoding := by
  let raw := Program.identity P.bitEncoding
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

/-- The raw state update is a composition of a generic framed-list append,
singleton framing, product routing, and exact fixed-field multiplication. -/
noncomputable def rawPaletteProductStepProgram {d : ℕ}
    (P : Presentation d) :
    Program
      ((List (PaletteWeight P) × P.K) × PaletteWeight P)
      (List (PaletteWeight P) × P.K)
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding (paletteWeightEncoding P))
          P.bitEncoding)
        (paletteWeightEncoding P))
      (prodBitEncoding (listBitEncoding (paletteWeightEncoding P))
        P.bitEncoding) := by
  let W := paletteWeightEncoding P
  let L := listBitEncoding W
  let S := prodBitEncoding L P.bitEncoding
  let first : Program ((List (PaletteWeight P) × P.K) ×
      PaletteWeight P) (List (PaletteWeight P) × P.K)
      (prodBitEncoding S W) S := projectFirst S W
  let certificate : Program _ _ (prodBitEncoding S W) L :=
    (projectFirst L P.bitEncoding).comp first
  let value : Program _ _ (prodBitEncoding S W) P.bitEncoding :=
    (projectSecond L P.bitEncoding).comp first
  let entry : Program _ _ (prodBitEncoding S W) W :=
    projectSecond S W
  let updatedCertificate : Program _ _ (prodBitEncoding S W) L :=
    (appendFramedList W).comp
      (certificate.fanout ((singletonFramedList W).comp entry))
  let updatedValue : Program _ _ (prodBitEncoding S W)
      P.bitEncoding :=
    P.multiplicationProgram.comp
      (value.fanout ((erasePaletteWeightProgram P).comp entry))
  exact (updatedCertificate.fanout updatedValue).transport
    (fun input =>
      (input.1.1 ++ [input.2], input.1.2 * input.2.val))
    (fun _ => rfl)

@[simp] theorem rawPaletteProductStepProgram_run {d : ℕ}
    (P : Presentation d)
    (input : (List (PaletteWeight P) × P.K) × PaletteWeight P) :
    (rawPaletteProductStepProgram P).run input =
      (input.1.1 ++ [input.2], input.1.2 * input.2.val) :=
  rfl

/-- Restrict the raw update to certified states. The same standard machine
computes it because the restricted and raw words are identical. -/
noncomputable def paletteProductStepProgram {d : ℕ}
    (P : Presentation d) :
    Program (PaletteProductState P × PaletteWeight P)
      (PaletteProductState P)
      (stepInputEncoding
        (paletteProductStateEncoding P) (paletteWeightEncoding P))
      (paletteProductStateEncoding P) := by
  let raw := rawPaletteProductStepProgram P
  let inputMap : PaletteProductState P × PaletteWeight P →
      (List (PaletteWeight P) × P.K) × PaletteWeight P :=
    fun input => (input.1.val, input.2)
  refine {
    run := paletteProductStep P
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      inputMap (paletteProductStep P)
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · exact PolytimeComputable.transport_encoding
      inputMap (paletteProductStep P)
      (fun _ => rfl) (fun _ => rfl) raw.polytime

/-- A standard polynomial-time fold over any list of certified palette
weights; its output retains a certificate of every multiplied factor. -/
noncomputable def certifiedPaletteProductFold {d : ℕ}
    (P : Presentation d) :
    Program (PaletteProductState P × List (PaletteWeight P))
      (PaletteProductState P)
      (inputEncoding
        (paletteProductStateEncoding P) (paletteWeightEncoding P))
      (paletteProductStateEncoding P) :=
  threadedListFold
    (paletteProductStateEncoding P) (paletteWeightEncoding P)
    (paletteProductStepProgram P)
    (2 * (8 + 28 * P.dimension +
      8 * P.dimension * Nat.size P.heightBase) + 5) 1
    (paletteProductStep_prefixBound P)

/-- The empty certificate proves the initial product is one. -/
def emptyPaletteProductState {d : ℕ}
    (P : Presentation d) : PaletteProductState P :=
  ⟨([], 1), by simp⟩

/-- Extract the product component without altering its exact encoded word. -/
noncomputable def paletteProductValueProgram {d : ℕ}
    (P : Presentation d) :
    Program (PaletteProductState P) P.K
      (paletteProductStateEncoding P) P.bitEncoding := by
  let raw := projectSecond
    (listBitEncoding (paletteWeightEncoding P)) P.bitEncoding
  let inputMap : PaletteProductState P →
      List (PaletteWeight P) × P.K := Subtype.val
  have hinput (state : PaletteProductState P) :
      (prodBitEncoding
        (listBitEncoding (paletteWeightEncoding P))
        P.bitEncoding).encode (inputMap state) =
      (paletteProductStateEncoding P).encode state := rfl
  have houtput (state : PaletteProductState P) :
      P.bitEncoding.encode (raw.run (inputMap state)) =
      P.bitEncoding.encode state.val.2 := rfl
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

/-- Multiply a complete list of palette members using the generic standard
threaded-list host. The initial state is the certified empty product. -/
noncomputable def certifiedPaletteListProductProgram {d : ℕ}
    (P : Presentation d) :
    Program (List (PaletteWeight P)) P.K
      (listBitEncoding (paletteWeightEncoding P)) P.bitEncoding := by
  let W := paletteWeightEncoding P
  let L := listBitEncoding W
  let S := paletteProductStateEncoding P
  let initial : Program (List (PaletteWeight P))
      (PaletteProductState P × List (PaletteWeight P))
      L (inputEncoding S W) :=
    (constant L S (emptyPaletteProductState P)).fanout
      (Program.identity L)
  exact ((paletteProductValueProgram P).comp
    ((certifiedPaletteProductFold P).comp initial)).transport
      (fun entries => (entries.map Subtype.val).prod)
      (fun entries => by
        have hcertificate :=
          (stateAfter (paletteProductStep P)
            (emptyPaletteProductState P) entries).property
        change
          (stateAfter (paletteProductStep P)
            (emptyPaletteProductState P) entries).val.2 =
          (entries.map Subtype.val).prod
        rw [hcertificate,
          paletteProductStep_stateAfter_factors]
        simp [emptyPaletteProductState])

@[simp] theorem certifiedPaletteListProductProgram_run {d : ℕ}
    (P : Presentation d) (entries : List (PaletteWeight P)) :
    (certifiedPaletteListProductProgram P).run entries =
      (entries.map Subtype.val).prod := rfl

end

end Undec.Core.Holant.Bridge
