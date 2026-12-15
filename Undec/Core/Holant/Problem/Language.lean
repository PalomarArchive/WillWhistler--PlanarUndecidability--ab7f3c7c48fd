module

public import Undec.Core.Holant.Core.FiniteTensor

/-!
# Finite indexed constraint languages

Fixed-cell CSP and Holant complexity treats the constraint language as a
constant while instances grow.  This module represents such a language by a
finite canonical label range `Fin signatureCount`, with an ordered arity for
each label.  Weighted and relational languages share the same arity layer.

This is deliberately not the eventual algebraic `CellCode` language used by
the boundary classifier.  It is the semantic target to which a frozen cell
code can later denote.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

universe u

/-- A finite canonically indexed family of ordered arities. -/
structure IndexedArityFamily where
  /-- Number of available labels. -/
  signatureCount : ℕ
  /-- Ordered arity carried by each canonical label. -/
  arity : Fin signatureCount → ℕ

namespace IndexedArityFamily

/-- Effective finite arity family denoted by a canonical list. -/
def ofList (arities : List ℕ) : IndexedArityFamily where
  signatureCount := arities.length
  arity label := arities.get label

@[simp]
theorem ofList_signatureCount (arities : List ℕ) :
    (ofList arities).signatureCount = arities.length :=
  rfl

@[simp]
theorem ofList_arity (arities : List ℕ)
    (label : Fin arities.length) :
    (ofList arities).arity label = arities.get label :=
  rfl

end IndexedArityFamily

/-- A fixed finite weighted constraint language. -/
structure WeightedLanguage
    (R : Type u) (domainCardinality : ℕ)
    extends IndexedArityFamily where
  /-- Signature denoted by each canonical label. -/
  signature :
    (label : Fin signatureCount) →
      Signature R domainCardinality (arity label)

/-- A fixed finite relational decision language. -/
structure DecisionLanguage (domainCardinality : ℕ)
    extends IndexedArityFamily where
  /-- Relation denoted by each canonical label. -/
  relation :
    (label : Fin signatureCount) →
      Assignment domainCardinality (arity label) → Prop
  /-- Every relation in the finite language is decidable. -/
  relationDecidable :
    (label : Fin signatureCount) →
      DecidablePred (relation label)

namespace DecisionLanguage

variable {domainCardinality : ℕ}

/-- Natural-valued indicator language associated with a relational
decision language. -/
def indicatorWeightedLanguage
    (language : DecisionLanguage domainCardinality) :
    WeightedLanguage ℕ domainCardinality where
  signatureCount := language.signatureCount
  arity := language.arity
  signature label :=
    letI := language.relationDecidable label
    fun assignment =>
      if language.relation label assignment then 1 else 0

end DecisionLanguage

namespace WeightedLanguage

/-- Regard a Boolean-valued weighted language as a relational decision
language by accepting exactly the entries equal to `true`. -/
def toDecisionLanguage
    {domainCardinality : ℕ}
    (language : WeightedLanguage Bool domainCardinality) :
    DecisionLanguage domainCardinality where
  signatureCount := language.signatureCount
  arity := language.arity
  relation label assignment :=
    language.signature label assignment = true
  relationDecidable _ _ :=
    inferInstance

end WeightedLanguage

end Undec.Core.Holant.Problem
