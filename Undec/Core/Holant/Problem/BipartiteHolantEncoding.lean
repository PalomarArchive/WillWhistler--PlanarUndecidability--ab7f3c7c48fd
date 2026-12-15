module

public import Undec.Core.Holant.Problem.CSPEncoding
public import Undec.Core.Holant.Problem.Holant

/-!
# Finite bipartite-Holant instance codes

A raw bipartite Holant code stores one edge count and separate ordered
constraint-occurrence tables for the left and right vertex classes.
Validation is relative to two fixed indexed languages.  It checks ordinary
CSP bounds on each side and then checks that every edge occurs exactly once
on the left and once on the right.

The checked complexity encoding unary-witnesses the edge count; the two
constraint lists already witness their vertex and port counts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Holant

universe u

/-- Unchecked numeric code for a bipartite Holant instance. -/
structure RawBipartiteInstance where
  /-- Declared number of graph edges. -/
  edgeCount : ℕ
  /-- Ordered left-side constraint occurrences. -/
  leftConstraints : List CSP.RawConstraint
  /-- Ordered right-side constraint occurrences. -/
  rightConstraints : List CSP.RawConstraint
  deriving DecidableEq

namespace RawBipartiteInstance

/-- Product type used by bipartite-instance serialisation. -/
abbrev Serialised :=
  ℕ × (List CSP.RawConstraint × List CSP.RawConstraint)

/-- Serialise a raw bipartite Holant code. -/
def serialise (code : RawBipartiteInstance) : Serialised :=
  (code.edgeCount, (code.leftConstraints, code.rightConstraints))

/-- Recover a raw bipartite Holant code from its serialised fields. -/
def deserialise (fields : Serialised) : RawBipartiteInstance where
  edgeCount := fields.1
  leftConstraints := fields.2.1
  rightConstraints := fields.2.2

@[simp]
theorem deserialise_serialise
    (code : RawBipartiteInstance) :
    deserialise code.serialise = code := by
  cases code
  rfl

/-- Compact canonical encoding of unchecked bipartite Holant codes. -/
def bitEncoding : BitEncoding RawBipartiteInstance where
  encode code :=
    (prodBitEncoding natBitEncoding
      (prodBitEncoding
        (listBitEncoding CSP.RawConstraint.bitEncoding)
        (listBitEncoding CSP.RawConstraint.bitEncoding))).encode
      code.serialise
  decode bits :=
    deserialise <$>
      (prodBitEncoding natBitEncoding
        (prodBitEncoding
          (listBitEncoding CSP.RawConstraint.bitEncoding)
          (listBitEncoding CSP.RawConstraint.bitEncoding))).decode bits
  decode_encode code := by
    simp

/-- Exact encoded length of the compact bipartite representation. -/
@[simp]
theorem bitEncoding_size
    (code : RawBipartiteInstance) :
    bitEncoding.size code =
      2 * natBitEncoding.size code.edgeCount + 1 +
        (2 *
            (listBitEncoding CSP.RawConstraint.bitEncoding).size
              code.leftConstraints +
          1 +
            (listBitEncoding CSP.RawConstraint.bitEncoding).size
              code.rightConstraints) := by
  change
    (prodBitEncoding natBitEncoding
      (prodBitEncoding
        (listBitEncoding CSP.RawConstraint.bitEncoding)
        (listBitEncoding CSP.RawConstraint.bitEncoding))).size
          code.serialise =
      _
  simp [serialise]

/-- Dimension-witnessed encoding of unchecked bipartite Holant codes. -/
def complexityBitEncoding :
    BitEncoding RawBipartiteInstance where
  encode code :=
    (prodBitEncoding unaryNatBitEncoding
      (prodBitEncoding
        (listBitEncoding CSP.RawConstraint.bitEncoding)
        (listBitEncoding CSP.RawConstraint.bitEncoding))).encode
      code.serialise
  decode bits :=
    deserialise <$>
      (prodBitEncoding unaryNatBitEncoding
        (prodBitEncoding
          (listBitEncoding CSP.RawConstraint.bitEncoding)
          (listBitEncoding CSP.RawConstraint.bitEncoding))).decode bits
  decode_encode code := by
    simp

/-- Exact encoded length of the dimension-witnessed bipartite
representation. -/
@[simp]
theorem complexityBitEncoding_size
    (code : RawBipartiteInstance) :
    complexityBitEncoding.size code =
      2 * unaryNatBitEncoding.size code.edgeCount + 1 +
        (2 *
            (listBitEncoding CSP.RawConstraint.bitEncoding).size
              code.leftConstraints +
          1 +
            (listBitEncoding CSP.RawConstraint.bitEncoding).size
              code.rightConstraints) := by
  change
    (prodBitEncoding unaryNatBitEncoding
      (prodBitEncoding
        (listBitEncoding CSP.RawConstraint.bitEncoding)
        (listBitEncoding CSP.RawConstraint.bitEncoding))).size
          code.serialise =
      _
  simp [serialise]

/-- The declared edge count is bounded by the complexity-encoded input
length, including for a vertex-free instance. -/
theorem edgeCount_le_complexityBitEncoding_size
    (code : RawBipartiteInstance) :
    code.edgeCount ≤ complexityBitEncoding.size code := by
  rw [complexityBitEncoding_size,
    unaryNatBitEncoding_size code.edgeCount]
  omega

/-- Underlying raw CSP code for the left vertex class. -/
def leftCode (code : RawBipartiteInstance) :
    CSP.RawInstance where
  variableCount := code.edgeCount
  constraints := code.leftConstraints

/-- Underlying raw CSP code for the right vertex class. -/
def rightCode (code : RawBipartiteInstance) :
    CSP.RawInstance where
  variableCount := code.edgeCount
  constraints := code.rightConstraints

/-- Every edge in one validated side occurs at exactly one ordered port. -/
def HasSideIncidence
    (family : IndexedArityFamily)
    (side : CSP.RawInstance)
    (hwell : side.WellFormed family) : Prop :=
  EdgeCSP.HasDegree
    (fun index : Fin side.constraints.length =>
      family.arity (side.labelAt hwell index))
    (fun index => side.variableAt hwell index)
    1

/-- The degree-one condition on one finite side is decidable. -/
instance instDecidableHasSideIncidence
    (family : IndexedArityFamily)
    (side : CSP.RawInstance)
    (hwell : side.WellFormed family) :
    Decidable (HasSideIncidence family side hwell) := by
  unfold HasSideIncidence EdgeCSP.HasDegree
  infer_instance

/-- Full finite validation of a bipartite Holant code against fixed left and
right arity families. -/
structure WellFormed
    (leftFamily rightFamily : IndexedArityFamily)
    (code : RawBipartiteInstance) : Prop where
  /-- Label, arity, and edge bounds on the left side. -/
  leftWellFormed : code.leftCode.WellFormed leftFamily
  /-- Label, arity, and edge bounds on the right side. -/
  rightWellFormed : code.rightCode.WellFormed rightFamily
  /-- Every edge occurs exactly once on the left. -/
  leftIncidence :
    HasSideIncidence leftFamily code.leftCode leftWellFormed
  /-- Every edge occurs exactly once on the right. -/
  rightIncidence :
    HasSideIncidence rightFamily code.rightCode rightWellFormed

/-- Full bipartite Holant code validation is decidable. -/
instance instDecidableWellFormed
    (leftFamily rightFamily : IndexedArityFamily)
    (code : RawBipartiteInstance) :
    Decidable (code.WellFormed leftFamily rightFamily) := by
  by_cases hleft : code.leftCode.WellFormed leftFamily
  · by_cases hright : code.rightCode.WellFormed rightFamily
    · by_cases hleftIncidence :
        HasSideIncidence leftFamily code.leftCode hleft
      · by_cases hrightIncidence :
          HasSideIncidence rightFamily code.rightCode hright
        · exact isTrue
            { leftWellFormed := hleft
              rightWellFormed := hright
              leftIncidence := hleftIncidence
              rightIncidence := hrightIncidence }
        · exact isFalse fun hwell => by
            apply hrightIncidence
            simpa only using hwell.rightIncidence
      · exact isFalse fun hwell => by
          apply hleftIncidence
          simpa only using hwell.leftIncidence
    · exact isFalse fun hwell =>
        hright hwell.rightWellFormed
  · exact isFalse fun hwell =>
      hleft hwell.leftWellFormed

/-- Validated bipartite Holant code bundled with its proof. -/
abbrev CheckedInstance
    (leftFamily rightFamily : IndexedArityFamily) :=
  { code : RawBipartiteInstance //
      code.WellFormed leftFamily rightFamily }

/-- Compact encoding of checked bipartite Holant instances. -/
def checkedBitEncoding
    (leftFamily rightFamily : IndexedArityFamily) :
    BitEncoding (CheckedInstance leftFamily rightFamily) where
  encode checked := bitEncoding.encode checked.val
  decode bits := do
    let code ← bitEncoding.decode bits
    if hwell : code.WellFormed leftFamily rightFamily then
      some ⟨code, hwell⟩
    else
      none
  decode_encode checked := by
    rw [bitEncoding.decode_encode]
    simp [checked.prop]

/-- Checked compact size equals the underlying raw code size. -/
@[simp]
theorem checkedBitEncoding_size
    (leftFamily rightFamily : IndexedArityFamily)
    (checked : CheckedInstance leftFamily rightFamily) :
    (checkedBitEncoding leftFamily rightFamily).size checked =
      bitEncoding.size checked.val :=
  rfl

/-- Dimension-witnessed encoding of checked bipartite Holant instances. -/
def checkedComplexityBitEncoding
    (leftFamily rightFamily : IndexedArityFamily) :
    BitEncoding (CheckedInstance leftFamily rightFamily) where
  encode checked := complexityBitEncoding.encode checked.val
  decode bits := do
    let code ← complexityBitEncoding.decode bits
    if hwell : code.WellFormed leftFamily rightFamily then
      some ⟨code, hwell⟩
    else
      none
  decode_encode checked := by
    rw [complexityBitEncoding.decode_encode]
    simp [checked.prop]

/-- Checked complexity size equals the underlying raw code size. -/
@[simp]
theorem checkedComplexityBitEncoding_size
    (leftFamily rightFamily : IndexedArityFamily)
    (checked : CheckedInstance leftFamily rightFamily) :
    (checkedComplexityBitEncoding leftFamily rightFamily).size checked =
      complexityBitEncoding.size checked.val :=
  rfl

/-- Denote a validated numeric code as a native weighted bipartite Holant
instance. -/
def denote
    {R : Type u} {domainCardinality : ℕ}
    (leftLanguage rightLanguage :
      WeightedLanguage R domainCardinality)
    (code : RawBipartiteInstance)
    (hwell :
      code.WellFormed
        leftLanguage.toIndexedArityFamily
        rightLanguage.toIndexedArityFamily) :
    BipartiteWeightedInstance R domainCardinality where
  LeftVertex := Fin code.leftConstraints.length
  RightVertex := Fin code.rightConstraints.length
  Edge := Fin code.edgeCount
  leftArity index :=
    leftLanguage.arity
      (code.leftCode.labelAt hwell.leftWellFormed index)
  rightArity index :=
    rightLanguage.arity
      (code.rightCode.labelAt hwell.rightWellFormed index)
  leftSignature index :=
    leftLanguage.signature
      (code.leftCode.labelAt hwell.leftWellFormed index)
  rightSignature index :=
    rightLanguage.signature
      (code.rightCode.labelAt hwell.rightWellFormed index)
  leftEdgeAt index :=
    code.leftCode.variableAt hwell.leftWellFormed index
  rightEdgeAt index :=
    code.rightCode.variableAt hwell.rightWellFormed index
  leftIncidence :=
    hwell.leftIncidence
  rightIncidence :=
    hwell.rightIncidence

/-- A denoted bipartite Holant code evaluates exactly to its native
partition function under the common tensor-network semantics. -/
theorem evaluate_denote
    {R : Type u} [CommSemiring R] {domainCardinality : ℕ}
    (leftLanguage rightLanguage :
      WeightedLanguage R domainCardinality)
    (code : RawBipartiteInstance)
    (hwell :
      code.WellFormed
        leftLanguage.toIndexedArityFamily
        rightLanguage.toIndexedArityFamily) :
    Undec.Core.Holant.Instance.evaluate
        (code.denote leftLanguage rightLanguage hwell).toTensorNetwork =
      (code.denote leftLanguage rightLanguage hwell).partitionFunction :=
  BipartiteWeightedInstance.evaluate_toTensorNetwork _

end RawBipartiteInstance

end Undec.Core.Holant.Problem.Holant
