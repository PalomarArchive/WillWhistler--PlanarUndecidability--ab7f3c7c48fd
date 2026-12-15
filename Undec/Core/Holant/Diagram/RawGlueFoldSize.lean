module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Diagram.RawGlueFold
public import Undec.Core.Holant.Diagram.RawGlueSize
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of total raw interface gluing

Naively composing the cubic one-pair representation bound once per
interface port would lose the intended polynomial statement.  This module
instead proves the aggregate invariants of the complete fold:

- table entry counts never increase;
- non-scalar table payload bit lengths remain bounded by the initial code;
- the free-circle count grows numerically by at most the interface arity.

These facts give one direct cubic output-size bound under an exact encoding
of `(code, outerBoundaryCount, interfaceArity)`.  This is a representation
theorem, not a running-time theorem.  Correctness, parsing, effectivity,
source preservation, and bit-machine time have separate audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Exact external encoding for a raw interface-fold input. -/
def glueInterfaceInputBitEncoding :
    BitEncoding GlueInterfaceInput :=
  prodBitEncoding bitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- Uniform bit bound for all non-scalar table payloads of a raw shape. -/
structure TablePayloadBitSizeBound
    (code : RawShapeCode) (bound : ℕ) : Prop where
  attach :
    ∀ {entry}, entry ∈ code.attach →
      natBitEncoding.size entry ≤ bound
  pairing :
    ∀ {entry}, entry ∈ code.pairing →
      natBitEncoding.size entry ≤ bound
  arity :
    ∀ {entry}, entry ∈ code.arity →
      natBitEncoding.size entry ≤ bound
  portFlag :
    ∀ {row}, row ∈ code.portFlag →
      ∀ {entry}, entry ∈ row →
        natBitEncoding.size entry ≤ bound
  boundaryFlag :
    ∀ {entry}, entry ∈ code.boundaryFlag →
      natBitEncoding.size entry ≤ bound

/-- The complete raw encoding bounds every initial table payload. -/
theorem tablePayloadBitSizeBound
    (code : RawShapeCode) :
    TablePayloadBitSizeBound code
      (bitEncoding.size code) := by
  constructor
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro row hrow entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise, hrow]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry

private theorem TablePayloadBitSizeBound.partnerIndex
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (flag : ℕ) :
    natBitEncoding.size (code.partnerIndex flag) ≤
      bound := by
  by_cases hflag : flag < code.pairing.length
  · rw [RawShapeCode.partnerIndex,
      List.getD_eq_getElem
        (l := code.pairing) (d := 0) hflag]
    exact
      hbound.pairing
        (List.getElem_mem hflag)
  · rw [RawShapeCode.partnerIndex,
      List.getD_eq_default code.pairing 0
        (Nat.le_of_not_gt hflag)]
    change 0 ≤ bound
    omega

private theorem TablePayloadBitSizeBound.rewirePartner
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (firstFlag secondFlag partner : ℕ)
    (hpartner : partner ∈ code.pairing) :
    natBitEncoding.size
        (RawShapeCode.rewirePartner
          firstFlag secondFlag
          (code.partnerIndex firstFlag)
          (code.partnerIndex secondFlag)
          partner) ≤
      bound := by
  unfold RawShapeCode.rewirePartner
  split
  · exact hbound.partnerIndex secondFlag
  · split
    · exact hbound.partnerIndex firstFlag
    · exact hbound.pairing hpartner

/-- One total raw pair glue preserves every non-scalar table-payload bit
bound exactly. -/
theorem TablePayloadBitSizeBound.gluePair
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (firstBoundary secondBoundary : ℕ) :
    TablePayloadBitSizeBound
      (code.gluePair firstBoundary secondBoundary)
      bound := by
  constructor
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdErased, rfl⟩
    have hold : oldEntry ∈ code.attach :=
      eraseTwo_subset _ _ _ holdErased
    exact
      (natBitEncoding_size_mono
        (compressBoundaryAttachment_le
          firstBoundary secondBoundary
          oldEntry)).trans
        (hbound.attach hold)
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨rewiredEntry, hrewiredErased, rfl⟩
    have hrewired :
        rewiredEntry ∈
          code.pairing.map
            (RawShapeCode.rewirePartner
              (code.boundaryFlagIndex
                firstBoundary)
              (code.boundaryFlagIndex
                secondBoundary)
              (code.partnerIndex
                (code.boundaryFlagIndex
                  firstBoundary))
              (code.partnerIndex
                (code.boundaryFlagIndex
                  secondBoundary))) :=
      eraseTwo_subset _ _ _ hrewiredErased
    rw [List.mem_map] at hrewired
    rcases hrewired with
      ⟨oldPartner, holdPartner, rfl⟩
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          (RawShapeCode.rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))
            oldPartner))).trans
        (hbound.rewirePartner
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldPartner holdPartner)
  · intro entry hentry
    exact hbound.arity hentry
  · intro row hrow entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hrow
    rcases hrow with ⟨oldRow, holdRow, rfl⟩
    rw [List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdEntry, rfl⟩
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldEntry)).trans
        (hbound.portFlag holdRow holdEntry)
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdErased, rfl⟩
    have hold : oldEntry ∈ code.boundaryFlag :=
      eraseTwo_subset _ _ _ holdErased
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldEntry)).trans
        (hbound.boundaryFlag hold)

/-- The complete raw interface fold preserves a non-scalar payload bound. -/
theorem TablePayloadBitSizeBound.glueInterface
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (outerBoundaryCount interfaceArity : ℕ) :
    TablePayloadBitSizeBound
      (RawShapeCode.glueInterface
        outerBoundaryCount interfaceArity code)
      bound := by
  induction interfaceArity generalizing code with
  | zero =>
      exact hbound
  | succ n induction =>
      rw [RawShapeCode.glueInterface_succ]
      exact
        induction
          (hbound.gluePair
            (outerBoundaryCount + n)
            (outerBoundaryCount + (n + 1) + n))

/-- Total raw interface gluing never increases structural item count. -/
theorem glueInterface_itemCount_le
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).itemCount ≤
      code.itemCount := by
  induction interfaceArity generalizing code with
  | zero =>
      exact Nat.le_refl _
  | succ n induction =>
      rw [glueInterface_succ]
      exact
        (induction
          (code.gluePair
            (outerBoundaryCount + n)
            (outerBoundaryCount +
              (n + 1) + n))).trans
          (gluePair_itemCount_le code
            (outerBoundaryCount + n)
            (outerBoundaryCount +
              (n + 1) + n))

/-- Total raw interface gluing preserves the number of outer serialisation
rows, including malformed extra port rows. -/
theorem glueInterface_serialise_length
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).serialise.length =
      code.serialise.length := by
  induction interfaceArity generalizing code with
  | zero =>
      rfl
  | succ n induction =>
      rw [glueInterface_succ, induction]
      exact
        gluePair_serialise_length code
          (outerBoundaryCount + n)
          (outerBoundaryCount + (n + 1) + n)

/-- One pair glue increases the free-circle counter by at most one. -/
theorem gluePair_circles_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (code.gluePair
      firstBoundary secondBoundary).circles ≤
      code.circles + 1 := by
  simp only [RawShapeCode.gluePair]
  split <;> omega

/-- The complete fold increases the free-circle counter by at most the
requested interface arity. -/
theorem glueInterface_circles_le
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).circles ≤
      code.circles + interfaceArity := by
  induction interfaceArity generalizing code with
  | zero =>
      rw [glueInterface_zero]
      omega
  | succ n induction =>
      rw [glueInterface_succ]
      exact
        (induction
          (code.gluePair
            (outerBoundaryCount + n)
            (outerBoundaryCount +
              (n + 1) + n))).trans
          (by
            have hstep :=
              gluePair_circles_le code
                (outerBoundaryCount + n)
                (outerBoundaryCount +
                  (n + 1) + n)
            omega)

/-- Every natural payload in the completely folded serialisation has bit
length bounded by the initial code length plus the binary length of the
interface arity and one carry bit. -/
theorem glueInterface_tableEntry_bitSize_le
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ)
    {row : List ℕ}
    (hrow :
      row ∈
        (glueInterface outerBoundaryCount
          interfaceArity code).serialise)
    {entry : ℕ} (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      bitEncoding.size code +
        natBitEncoding.size interfaceArity + 1 := by
  let output :=
    glueInterface outerBoundaryCount
      interfaceArity code
  have hpayload :=
    (tablePayloadBitSizeBound code).glueInterface
      outerBoundaryCount interfaceArity
  simp only [serialise, List.mem_append,
    List.mem_cons, List.not_mem_nil,
    or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (by
            rw [glueInterface_flagCount]
            exact Nat.sub_le _ _)).trans
          ((flagCount_bitSize_le code).trans
            (by omega))
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [glueInterface_vertexCount]
      exact
        (vertexCount_bitSize_le code).trans
          (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (by
            rw [glueInterface_boundaryCount]
            exact Nat.sub_le _ _)).trans
          ((boundaryCount_bitSize_le code).trans
            (by omega))
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono
          (glueInterface_circles_le
            code outerBoundaryCount
            interfaceArity)).trans
          ((natBitEncoding_size_add_le
            code.circles interfaceArity).trans
              (by
                have hcircles :=
                  circles_bitSize_le code
                omega))
    · exact
        (hpayload.attach hentry).trans
          (by omega)
    · exact
        (hpayload.pairing hentry).trans
          (by omega)
    · exact
        (hpayload.arity hentry).trans
          (by omega)
    · exact
        (hpayload.boundaryFlag hentry).trans
          (by omega)
  · exact
      (hpayload.portFlag hport hentry).trans
        (by omega)

/-- Direct aggregate representation bound for the complete raw interface
fold. -/
theorem glueInterface_bitSize_le
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    let shapeSize := bitEncoding.size code
    let aritySize :=
      natBitEncoding.size interfaceArity
    bitEncoding.size
        (glueInterface outerBoundaryCount
          interfaceArity code) ≤
      2 *
        (shapeSize *
          (2 *
              (shapeSize *
                  (shapeSize + aritySize + 2) +
                1) +
            1) +
        1) := by
  dsimp only
  let shapeSize := bitEncoding.size code
  let aritySize :=
    natBitEncoding.size interfaceArity
  let output :=
    glueInterface outerBoundaryCount
      interfaceArity code
  let rowBound :=
    2 *
      (shapeSize *
          (shapeSize + aritySize + 2) +
        1)
  have hrowLength :
      ∀ row ∈ output.serialise,
        row.length ≤ shapeSize := by
    intro row hrow
    exact
      (rowLength_le_itemCount output hrow).trans
        ((glueInterface_itemCount_le
          code outerBoundaryCount
          interfaceArity).trans
            (itemCount_le_bitSize code))
  have hrowSize :
      ∀ row ∈ output.serialise,
        (listBitEncoding natBitEncoding).size row ≤
          rowBound := by
    intro row hrow
    have hlist :=
      listBitEncoding_size_le natBitEncoding row
        (shapeSize + aritySize + 1)
        (by
          intro entry hentry
          exact
            glueInterface_tableEntry_bitSize_le
              code outerBoundaryCount
              interfaceArity hrow hentry)
    calc
      (listBitEncoding natBitEncoding).size row ≤
          2 *
            (row.length *
                (shapeSize + aritySize + 1 + 1) +
              1) :=
        hlist
      _ ≤ rowBound := by
        dsimp [rowBound]
        exact
          Nat.mul_le_mul_left 2
            (Nat.add_le_add_right
              (by
                simpa [Nat.add_assoc] using
                  Nat.mul_le_mul_right
                    (shapeSize + aritySize + 2)
                    (hrowLength row hrow))
              1)
  have hrowCount :
      output.serialise.length ≤ shapeSize := by
    dsimp [output]
    rw [glueInterface_serialise_length]
    exact serialise_length_le_bitSize code
  change
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤ _
  have houter :=
    listBitEncoding_size_le
      (listBitEncoding natBitEncoding)
      output.serialise rowBound hrowSize
  calc
    (listBitEncoding
      (listBitEncoding natBitEncoding)).size
        output.serialise ≤
      2 *
        (output.serialise.length *
            (rowBound + 1) +
          1) :=
      houter
    _ ≤
      2 *
        (shapeSize *
          (2 *
              (shapeSize *
                  (shapeSize + aritySize + 2) +
                1) +
            1) +
        1) := by
      dsimp [rowBound]
      exact
        Nat.mul_le_mul_left 2
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hrowCount) 1)

/-- The diagram component is a subrepresentation of the complete raw-fold
input. -/
theorem shape_bitSize_le_glueInterfaceInput
    (input : GlueInterfaceInput) :
    bitEncoding.size input.1 ≤
      glueInterfaceInputBitEncoding.size input := by
  simp [glueInterfaceInputBitEncoding]
  omega

/-- The interface-arity binary length is a subrepresentation of the
complete raw-fold input. -/
theorem interfaceArity_bitSize_le_glueInterfaceInput
    (input : GlueInterfaceInput) :
    natBitEncoding.size input.2.2 ≤
      glueInterfaceInputBitEncoding.size input := by
  simp [glueInterfaceInputBitEncoding]
  omega

/-- Total raw interface gluing has cubic output size under its exact input
and output encodings. -/
theorem glueInterface_polynomialOutputSize :
    Complexity.PolynomialOutputSize
      glueInterfaceInputBitEncoding bitEncoding
      glueInterfaceFromInput := by
  refine ⟨16, 3, ?_⟩
  rintro ⟨code, ⟨outerBoundaryCount,
    interfaceArity⟩⟩
  let shapeSize := bitEncoding.size code
  let aritySize :=
    natBitEncoding.size interfaceArity
  let inputSize :=
    glueInterfaceInputBitEncoding.size
      (code, (outerBoundaryCount,
        interfaceArity))
  have hexplicit :=
    glueInterface_bitSize_le code
      outerBoundaryCount interfaceArity
  have hshape : shapeSize ≤ inputSize :=
    shape_bitSize_le_glueInterfaceInput
      (code, (outerBoundaryCount,
        interfaceArity))
  have harity : aritySize ≤ inputSize :=
    interfaceArity_bitSize_le_glueInterfaceInput
      (code, (outerBoundaryCount,
        interfaceArity))
  have hfactor :
      shapeSize + aritySize + 2 ≤
        2 * (inputSize + 1) := by
    omega
  have hfirstProduct :
      shapeSize *
          (shapeSize + aritySize + 2) ≤
        inputSize * (2 * (inputSize + 1)) :=
    Nat.mul_le_mul hshape hfactor
  have hrowFactor :
      2 *
            (shapeSize *
                (shapeSize + aritySize + 2) +
              1) +
          1 ≤
        4 * (inputSize + 1) ^ 2 + 1 := by
    nlinarith
  have houterProduct :
      shapeSize *
          (2 *
              (shapeSize *
                  (shapeSize + aritySize + 2) +
                1) +
            1) ≤
        inputSize *
          (4 * (inputSize + 1) ^ 2 + 1) :=
    Nat.mul_le_mul hshape hrowFactor
  calc
    bitEncoding.size
        (glueInterfaceFromInput
          (code, (outerBoundaryCount,
            interfaceArity))) ≤
      2 *
        (shapeSize *
          (2 *
              (shapeSize *
                  (shapeSize + aritySize + 2) +
                1) +
            1) +
        1) :=
      hexplicit
    _ ≤ 16 * (inputSize + 1) ^ 3 := by
      nlinarith

end Undec.Core.Holant.Diagram.RawShapeCode
