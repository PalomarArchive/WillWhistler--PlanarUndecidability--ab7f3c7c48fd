module

public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Product
public import Undec.Core.Holant.Encoding.Table
public import Undec.Core.Holant.Encoding.UnaryNatural
public import Undec.Core.Holant.Problem.CSP
public import Undec.Core.Holant.Problem.Language

/-!
# Finite CSP instance codes

This module gives a canonical numeric code for instances over a fixed indexed
constraint language.  A constraint occurrence stores a language-label index
and an ordered list of variable indices.  Validation checks the label,
language arity, and every variable bound before denotation into the native
CSP semantics.

The compact storage format writes the declared variable count in binary.
The complexity format writes it in unary because isolated variables affect
the exact solution count without otherwise appearing in the incidence data.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.CSP

universe u

/-- An unchecked labelled constraint occurrence with an ordered numeric
scope. -/
structure RawConstraint where
  /-- Prospective index in a fixed finite constraint language. -/
  label : ℕ
  /-- Prospective variable index at each ordered port. -/
  scope : List ℕ
  deriving DecidableEq

namespace RawConstraint

/-- Two raw constraint records are equal when both stored fields are
equal. -/
@[ext]
theorem ext
    (first second : RawConstraint)
    (hlabel : first.label = second.label)
    (hscope : first.scope = second.scope) :
    first = second := by
  cases first
  cases second
  simp_all

/-- Product type used by the constraint-occurrence serialisation. -/
abbrev Serialised := ℕ × List ℕ

/-- Serialise a raw constraint occurrence. -/
def serialise (item : RawConstraint) : Serialised :=
  (item.label, item.scope)

/-- Recover a raw constraint occurrence from its serialised fields. -/
def deserialise (fields : Serialised) : RawConstraint where
  label := fields.1
  scope := fields.2

@[simp]
theorem deserialise_serialise (item : RawConstraint) :
    deserialise item.serialise = item := by
  cases item
  rfl

/-- Canonical bit encoding of a labelled ordered constraint occurrence. -/
def bitEncoding : BitEncoding RawConstraint where
  encode item :=
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode item.serialise
  decode bits :=
    deserialise <$>
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)).decode bits
  decode_encode item := by
    simp

/-- Public representation equation for one raw constraint occurrence. -/
theorem bitEncoding_encode (item : RawConstraint) :
    bitEncoding.encode item =
      productFirstFrame
          (natBitEncoding.encode item.label) ++
        (listBitEncoding natBitEncoding).encode
          item.scope :=
  rfl

/-- Exact encoded length of a raw constraint occurrence. -/
@[simp]
theorem bitEncoding_size (item : RawConstraint) :
    bitEncoding.size item =
      2 * natBitEncoding.size item.label + 1 +
        (listBitEncoding natBitEncoding).size item.scope := by
  change
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).size item.serialise = _
  simp [serialise]

/-- A raw occurrence has a valid language label, the prescribed arity, and
only in-range variable indices. -/
structure WellFormed
    (family : IndexedArityFamily)
    (variableCount : ℕ) (item : RawConstraint) : Prop where
  /-- The prospective language-label index is in range. -/
  label_lt : item.label < family.signatureCount
  /-- The ordered scope length agrees with the selected language arity. -/
  scopeLength :
    item.scope.length =
      family.arity ⟨item.label, label_lt⟩
  /-- Every prospective variable index is in range. -/
  variables_lt :
    ∀ value ∈ item.scope, value < variableCount

/-- Constraint-occurrence well-formedness is decidable by finite checks. -/
instance instDecidableWellFormed
    (family : IndexedArityFamily)
    (variableCount : ℕ) (item : RawConstraint) :
    Decidable (item.WellFormed family variableCount) := by
  by_cases hlabel : item.label < family.signatureCount
  · by_cases hlength :
      item.scope.length = family.arity ⟨item.label, hlabel⟩
    · by_cases hvariables :
        ∀ value ∈ item.scope, value < variableCount
      · exact isTrue
          { label_lt := hlabel
            scopeLength := hlength
            variables_lt := hvariables }
      · exact isFalse fun hwell =>
          hvariables hwell.variables_lt
    · exact isFalse fun hwell => by
        apply hlength
        simpa only using hwell.scopeLength
  · exact isFalse fun hwell =>
      hlabel hwell.label_lt

end RawConstraint

/-- An unchecked numeric CSP instance over a fixed language. -/
structure RawInstance where
  /-- Declared number of variables. -/
  variableCount : ℕ
  /-- Ordered list of constraint occurrences. -/
  constraints : List RawConstraint
  deriving DecidableEq

namespace RawInstance

/-- Two raw CSP records are equal when both stored fields are equal. -/
@[ext]
theorem ext
    (first second : RawInstance)
    (hvariableCount :
      first.variableCount = second.variableCount)
    (hconstraints :
      first.constraints = second.constraints) :
    first = second := by
  cases first
  cases second
  simp_all

/-- Product type used by the raw-instance serialisation. -/
abbrev Serialised := ℕ × List RawConstraint

/-- Total number of variable-index entries stored across all ordered
constraint scopes.  This is a representation-independent structural measure
used by instance compilers before bit-encoding costs are attached. -/
def scopeEntryCount (code : RawInstance) : ℕ :=
  (code.constraints.map fun item => item.scope.length).sum

/-- Serialise a raw CSP instance. -/
def serialise (code : RawInstance) : Serialised :=
  (code.variableCount, code.constraints)

/-- Recover a raw CSP instance from its serialised fields. -/
def deserialise (fields : Serialised) : RawInstance where
  variableCount := fields.1
  constraints := fields.2

@[simp]
theorem deserialise_serialise (code : RawInstance) :
    deserialise code.serialise = code := by
  cases code
  rfl

/-- Compact canonical bit encoding of unchecked CSP instances. -/
def bitEncoding : BitEncoding RawInstance where
  encode code :=
    (prodBitEncoding natBitEncoding
      (listBitEncoding RawConstraint.bitEncoding)).encode code.serialise
  decode bits :=
    deserialise <$>
      (prodBitEncoding natBitEncoding
        (listBitEncoding RawConstraint.bitEncoding)).decode bits
  decode_encode code := by
    simp

/-- Exact length of the compact raw-instance encoding. -/
@[simp]
theorem bitEncoding_size (code : RawInstance) :
    bitEncoding.size code =
      2 * natBitEncoding.size code.variableCount + 1 +
        (listBitEncoding RawConstraint.bitEncoding).size
          code.constraints := by
  change
    (prodBitEncoding natBitEncoding
      (listBitEncoding RawConstraint.bitEncoding)).size
        code.serialise =
      _
  simp [serialise]

/-- Dimension-witnessed bit encoding of unchecked CSP instances. -/
def complexityBitEncoding : BitEncoding RawInstance where
  encode code :=
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding RawConstraint.bitEncoding)).encode code.serialise
  decode bits :=
    deserialise <$>
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding RawConstraint.bitEncoding)).decode bits
  decode_encode code := by
    simp

/-- Public representation equation for the dimension-witnessed raw CSP
encoding. -/
theorem complexityBitEncoding_encode
    (code : RawInstance) :
    complexityBitEncoding.encode code =
      productFirstFrame
          (unaryNatBitEncoding.encode
            code.variableCount) ++
        (listBitEncoding
          RawConstraint.bitEncoding).encode
            code.constraints :=
  rfl

/-- Exact length of the dimension-witnessed raw-instance encoding. -/
@[simp]
theorem complexityBitEncoding_size (code : RawInstance) :
    complexityBitEncoding.size code =
      2 * unaryNatBitEncoding.size code.variableCount + 1 +
        (listBitEncoding RawConstraint.bitEncoding).size
          code.constraints := by
  change
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding RawConstraint.bitEncoding)).size
        code.serialise =
      _
  simp [serialise]

/-- The declared variable count is bounded by complexity-encoded input
length, including when every variable is isolated. -/
theorem variableCount_le_complexityBitEncoding_size
    (code : RawInstance) :
    code.variableCount ≤ complexityBitEncoding.size code := by
  rw [complexityBitEncoding_size,
    unaryNatBitEncoding_size code.variableCount]
  omega

/-- The number of stored constraint occurrences is bounded by the complete
dimension-witnessed input length. -/
theorem constraints_length_le_complexityBitEncoding_size
    (code : RawInstance) :
    code.constraints.length ≤
      complexityBitEncoding.size code := by
  have hlist :=
    length_le_listBitEncodingSize
      RawConstraint.bitEncoding code.constraints
  rw [complexityBitEncoding_size]
  omega

/-- Every occurrence in a raw instance is well formed over the fixed arity
family and declared variable range. -/
structure WellFormed
    (family : IndexedArityFamily) (code : RawInstance) : Prop where
  /-- All stored occurrences pass their local finite validation. -/
  constraintWellFormed :
    ∀ item ∈ code.constraints,
      item.WellFormed family code.variableCount

/-- Raw-instance well-formedness is decidable. -/
instance instDecidableWellFormed
    (family : IndexedArityFamily) (code : RawInstance) :
    Decidable (code.WellFormed family) := by
  apply decidable_of_iff
    (∀ item ∈ code.constraints,
      item.WellFormed family code.variableCount)
  constructor
  · exact fun h => ⟨h⟩
  · exact WellFormed.constraintWellFormed

/-- Read a constraint occurrence at an in-range list position. -/
def constraintAt (code : RawInstance)
    (index : Fin code.constraints.length) : RawConstraint :=
  Encoding.Table.entry code.constraints rfl index

/-- A constraint read from the instance table belongs to that table. -/
theorem constraintAt_mem (code : RawInstance)
    (index : Fin code.constraints.length) :
    code.constraintAt index ∈ code.constraints :=
  Encoding.Table.entry_mem code.constraints rfl index

/-- Local well-formedness evidence for a stored constraint position. -/
theorem constraintAtWellFormed
    {family : IndexedArityFamily}
    (code : RawInstance) (hwell : code.WellFormed family)
    (index : Fin code.constraints.length) :
    (code.constraintAt index).WellFormed family code.variableCount :=
  hwell.constraintWellFormed
    (code.constraintAt index) (code.constraintAt_mem index)

/-- Validated language label at a stored constraint position. -/
def labelAt
    {family : IndexedArityFamily}
    (code : RawInstance) (hwell : code.WellFormed family)
    (index : Fin code.constraints.length) :
    Fin family.signatureCount :=
  ⟨(code.constraintAt index).label,
    (code.constraintAtWellFormed hwell index).label_lt⟩

/-- Validated variable occupying an ordered stored constraint port. -/
def variableAt
    {family : IndexedArityFamily}
    (code : RawInstance) (hwell : code.WellFormed family)
    (index : Fin code.constraints.length)
    (port : Fin (family.arity (code.labelAt hwell index))) :
    Fin code.variableCount :=
  Encoding.Table.boundedEntry
    (code.constraintAt index).scope
    (code.constraintAtWellFormed hwell index).scopeLength
    (code.constraintAtWellFormed hwell index).variables_lt
    port

/-- Enumerating every checked source occurrence by its canonical finite
index reconstructs the stored constraint list. -/
theorem constraints_eq_ofFn_constraintAt
    (code : RawInstance) :
    code.constraints =
      List.ofFn code.constraintAt := by
  symm
  exact
    Encoding.Table.ofFn_entry
      code.constraints rfl

/-- A checked ordered scope is exactly the canonical list of its validated
finite variable selector. -/
theorem constraintAt_scope_eq_ofFn_variableAt
    {family : IndexedArityFamily}
    (code : RawInstance)
    (hwell : code.WellFormed family)
    (index : Fin code.constraints.length) :
    (code.constraintAt index).scope =
      List.ofFn fun port =>
        (code.variableAt hwell index port).val := by
  have htable :=
    Encoding.Table.map_ofFn_boundedEntry_finVal
      (code.constraintAt index).scope
      (code.constraintAtWellFormed hwell index).scopeLength
      (code.constraintAtWellFormed hwell index).variables_lt
  rw [List.map_ofFn] at htable
  exact htable.symm

/-- Well-formed raw instance bundled with its validation proof. -/
abbrev CheckedInstance (family : IndexedArityFamily) :=
  { code : RawInstance // code.WellFormed family }

/-- Compact encoding of well-formed instances over a fixed arity family. -/
def checkedBitEncoding (family : IndexedArityFamily) :
    BitEncoding (CheckedInstance family) where
  encode checked := bitEncoding.encode checked.val
  decode bits := do
    let code ← bitEncoding.decode bits
    if hwell : code.WellFormed family then
      some ⟨code, hwell⟩
    else
      none
  decode_encode checked := by
    rw [bitEncoding.decode_encode]
    simp [checked.prop]

/-- Checked compact encoding erases validation evidence literally. -/
@[simp]
theorem checkedBitEncoding_encode
    (family : IndexedArityFamily)
    (checked : CheckedInstance family) :
    (checkedBitEncoding family).encode checked =
      bitEncoding.encode checked.val :=
  rfl

/-- Encoding a checked instance has exactly the size of its raw code. -/
@[simp]
theorem checkedBitEncoding_size
    (family : IndexedArityFamily)
    (checked : CheckedInstance family) :
    (checkedBitEncoding family).size checked =
      bitEncoding.size checked.val :=
  rfl

/-- Dimension-witnessed encoding of well-formed instances over a fixed
arity family. -/
def checkedComplexityBitEncoding (family : IndexedArityFamily) :
    BitEncoding (CheckedInstance family) where
  encode checked := complexityBitEncoding.encode checked.val
  decode bits := do
    let code ← complexityBitEncoding.decode bits
    if hwell : code.WellFormed family then
      some ⟨code, hwell⟩
    else
      none
  decode_encode checked := by
    rw [complexityBitEncoding.decode_encode]
    simp [checked.prop]

/-- Checked dimension-witnessed encoding erases validation evidence
literally. -/
@[simp]
theorem checkedComplexityBitEncoding_encode
    (family : IndexedArityFamily)
    (checked : CheckedInstance family) :
    (checkedComplexityBitEncoding family).encode checked =
      complexityBitEncoding.encode checked.val :=
  rfl

/-- Complexity-encoding a checked instance has exactly the size of its raw
code. -/
@[simp]
theorem checkedComplexityBitEncoding_size
    (family : IndexedArityFamily)
    (checked : CheckedInstance family) :
    (checkedComplexityBitEncoding family).size checked =
      complexityBitEncoding.size checked.val :=
  rfl

/-- Denote a validated numeric code as a native weighted CSP instance over
the fixed language. -/
def denoteWeighted
    {R : Type u} {domainCardinality : ℕ}
    (language : WeightedLanguage R domainCardinality)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    WeightedInstance R domainCardinality where
  Variable := Fin code.variableCount
  Constraint := Fin code.constraints.length
  arity index :=
    language.arity
      (code.labelAt hwell index)
  signature index :=
    language.signature
      (code.labelAt hwell index)
  variableAt index :=
    code.variableAt hwell index

/-- Denote a validated numeric code as a native relational decision-CSP
instance over the fixed language. -/
def denoteDecision
    {domainCardinality : ℕ}
    (language : DecisionLanguage domainCardinality)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    DecisionInstance domainCardinality where
  Variable := Fin code.variableCount
  Constraint := Fin code.constraints.length
  arity index :=
    language.arity
      (code.labelAt hwell index)
  relation index :=
    language.relation
      (code.labelAt hwell index)
  relationDecidable index :=
    language.relationDecidable
      (code.labelAt hwell index)
  variableAt index :=
    code.variableAt hwell index

/-- Exact solution count denoted by a checked raw instance.  Packaging the
code and its validation proof into one argument gives downstream compilers
a non-dependent semantic function across which ordinary equality can be
transported. -/
def checkedDecisionSolutionCount
    {domainCardinality : ℕ}
    (language : DecisionLanguage domainCardinality)
    (checked :
      CheckedInstance language.toIndexedArityFamily) : ℕ :=
  (checked.val.denoteDecision
    language checked.prop).solutionCount

@[simp]
theorem checkedDecisionSolutionCount_mk
    {domainCardinality : ℕ}
    (language : DecisionLanguage domainCardinality)
    (code : RawInstance)
    (hwell :
      code.WellFormed language.toIndexedArityFamily) :
    checkedDecisionSolutionCount language ⟨code, hwell⟩ =
      (code.denoteDecision language hwell).solutionCount :=
  rfl

/-- Equal raw records denote the same exact decision-CSP solution count,
independently of the particular well-formedness proofs used to validate
them.  This is the proof-transport boundary used by raw compilers whose
record equality changes the type of their validation evidence. -/
theorem denoteDecision_solutionCount_congr
    {domainCardinality : ℕ}
    (language : DecisionLanguage domainCardinality)
    {first second : RawInstance}
    (hcode : first = second)
    (hfirst :
      first.WellFormed language.toIndexedArityFamily)
    (hsecond :
      second.WellFormed language.toIndexedArityFamily) :
    (first.denoteDecision language hfirst).solutionCount =
      (second.denoteDecision language hsecond).solutionCount := by
  subst second
  have hproof : hfirst = hsecond :=
    Subsingleton.elim _ _
  subst hsecond
  rfl

/-- A denoted weighted code evaluates through the common tensor-network
semantics to its native CSP partition function. -/
theorem evaluate_denoteWeighted
    {R : Type u} [CommSemiring R] {domainCardinality : ℕ}
    (language : WeightedLanguage R domainCardinality)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    Undec.Core.Holant.Instance.evaluate
        (code.denoteWeighted language hwell).toTensorNetwork =
      (code.denoteWeighted language hwell).partitionFunction :=
  WeightedInstance.evaluate_toTensorNetwork _

/-- A denoted relational code evaluates through natural-valued indicators
to its exact number of satisfying assignments. -/
theorem evaluate_denoteDecision
    {domainCardinality : ℕ}
    (language : DecisionLanguage domainCardinality)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    Undec.Core.Holant.Instance.evaluate
        (code.denoteDecision language hwell).toTensorNetwork =
      (code.denoteDecision language hwell).solutionCount :=
  DecisionInstance.evaluate_toTensorNetwork _

end RawInstance

end Undec.Core.Holant.Problem.CSP
