module

public import Undec.Core.Holant.Algorithm.Basic
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Typed reduction currencies

This file provides the small, stable semantic core of the reduction layer.
Decision many-one reductions, parsimonious exact-value reductions,
recoverable-value reductions, and finite-query reductions are deliberately
different structures.

Polynomial-time structures end at `Undec.Core.Holant.Complexity.PolytimeComputable`;
they therefore assert standard bit-machine complexity rather than an
algebraic operation count.  Composition of the semantic and merely
computable structures is available here.  Polynomial-time composition uses
the standard-machine composition theorem and an explicit representation-size
certificate for the intermediate transformation.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction

universe u v w x

/-- A transformation preserves a source restriction when every restricted
source input is sent to a restricted target input.  The predicates can state
planarity, bipartiteness, genus, a promise, or any conjunction of these. -/
def Preserves {Source : Type u} {Target : Type v}
    (transform : Source → Target)
    (sourceRestriction : Source → Prop)
    (targetRestriction : Target → Prop) : Prop :=
  ∀ input, sourceRestriction input → targetRestriction (transform input)

namespace Preserves

/-- The identity transformation preserves every restriction. -/
theorem identity {Input : Type u} (restriction : Input → Prop) :
    Preserves id restriction restriction :=
  fun _ => id

/-- Source preservation composes independently of the reduction currency. -/
theorem comp {First : Type u} {Middle : Type v} {Last : Type w}
    {initial : First → Middle} {second : Middle → Last}
    {firstRestriction : First → Prop}
    {middleRestriction : Middle → Prop}
    {lastRestriction : Last → Prop}
    (hsecond :
      Preserves second middleRestriction lastRestriction)
    (hinitial :
      Preserves initial firstRestriction middleRestriction) :
    Preserves (second ∘ initial) firstRestriction lastRestriction :=
  fun input hinput => hsecond _ (hinitial input hinput)

end Preserves

namespace Decision

/-- A semantic many-one reduction between decision predicates. -/
structure ManyOne {Source : Type u} {Target : Type v}
    (source : Source → Prop) (target : Target → Prop) where
  /-- Construct the target instance. -/
  transform : Source → Target
  /-- The construction preserves yes and no answers. -/
  correct : ∀ input, target (transform input) ↔ source input

namespace ManyOne

/-- Identity decision reduction. -/
def identity {Input : Type u} (problem : Input → Prop) :
    ManyOne problem problem where
  transform := id
  correct := fun _ => Iff.rfl

/-- Semantic composition of decision many-one reductions. -/
def comp {First : Type u} {Middle : Type v} {Last : Type w}
    {first : First → Prop} {middle : Middle → Prop}
    {last : Last → Prop}
    (second : ManyOne middle last) (initial : ManyOne first middle) :
    ManyOne first last where
  transform := second.transform ∘ initial.transform
  correct := fun input =>
    (second.correct (initial.transform input)).trans
      (initial.correct input)

@[simp]
theorem identity_transform {Input : Type u} (problem : Input → Prop)
    (input : Input) :
    (identity problem).transform input = input :=
  rfl

@[simp]
theorem comp_transform {First : Type u} {Middle : Type v}
    {Last : Type w} {first : First → Prop} {middle : Middle → Prop}
    {last : Last → Prop}
    (second : ManyOne middle last) (initial : ManyOne first middle)
    (input : First) :
    (second.comp initial).transform input =
      second.transform (initial.transform input) :=
  rfl

end ManyOne

/-- A decision many-one reduction whose transformation has explicit
partial-recursive computational content. -/
structure EffectiveManyOne
    {Source : Type u} {Target : Type v}
    [Primcodable Source] [Primcodable Target]
    (source : Source → Prop) (target : Target → Prop) where
  /-- Effective target-instance construction. -/
  transform : Algorithm.TotalAlgorithm Source Target
  /-- Semantic correctness of the construction. -/
  correct : ∀ input, target (transform.run input) ↔ source input

namespace EffectiveManyOne

/-- Forget effectiveness and retain the semantic reduction. -/
def toManyOne {Source : Type u} {Target : Type v}
    [Primcodable Source] [Primcodable Target]
    {source : Source → Prop} {target : Target → Prop}
    (reduction : EffectiveManyOne source target) :
    ManyOne source target where
  transform := reduction.transform.run
  correct := reduction.correct

/-- Effective identity reduction. -/
def identity {Input : Type u} [Primcodable Input]
    (problem : Input → Prop) : EffectiveManyOne problem problem where
  transform := Algorithm.TotalAlgorithm.identity
  correct := fun _ => Iff.rfl

/-- Composition preserves proof-level effectiveness. -/
def comp {First : Type u} {Middle : Type v} {Last : Type w}
    [Primcodable First] [Primcodable Middle] [Primcodable Last]
    {first : First → Prop} {middle : Middle → Prop}
    {last : Last → Prop}
    (second : EffectiveManyOne middle last)
    (initial : EffectiveManyOne first middle) :
    EffectiveManyOne first last where
  transform := second.transform.comp initial.transform
  correct := fun input =>
    (second.correct (initial.transform.run input)).trans
      (initial.correct input)

end EffectiveManyOne

/-- A standard-bit-polynomial decision many-one reduction under explicit
source and target encodings. -/
structure PolytimeManyOne
    {Source : Type} {Target : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (source : Source → Prop) (target : Target → Prop) where
  /-- Target-instance construction. -/
  transform : Source → Target
  /-- Yes/no correctness. -/
  correct : ∀ input, target (transform input) ↔ source input
  /-- Standard Turing-machine polynomial-time bound. -/
  polytime :
    Complexity.PolytimeComputable sourceEncoding targetEncoding transform

namespace PolytimeManyOne

/-- Forget the bit bound and retain the semantic decision reduction. -/
def toManyOne {Source Target : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    {source : Source → Prop} {target : Target → Prop}
    (reduction :
      PolytimeManyOne sourceEncoding targetEncoding source target) :
    ManyOne source target where
  transform := reduction.transform
  correct := reduction.correct

/-- Polynomial-time identity reduction. -/
def identity {Input : Type} (encoding : BitEncoding Input)
    (problem : Input → Prop) :
    PolytimeManyOne encoding encoding problem problem where
  transform := id
  correct := fun _ => Iff.rfl
  polytime := Complexity.identity_polytime encoding

/-- Polynomial-time decision reductions compose when the first
transformation's encoded output has an explicit polynomial size bound. -/
def comp
    {First Middle Last : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Prop}
    {middle : Middle → Prop}
    {last : Last → Prop}
    (second :
      PolytimeManyOne
        middleEncoding lastEncoding middle last)
    (initial :
      PolytimeManyOne
        firstEncoding middleEncoding first middle)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform) :
    PolytimeManyOne
      firstEncoding lastEncoding first last where
  transform :=
    second.transform ∘ initial.transform
  correct input :=
    (second.correct (initial.transform input)).trans
      (initial.correct input)
  polytime :=
    Complexity.PolytimeComputable.comp
      second.polytime initial.polytime middleSize

@[simp]
theorem comp_transform
    {First Middle Last : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Prop}
    {middle : Middle → Prop}
    {last : Last → Prop}
    (second :
      PolytimeManyOne
        middleEncoding lastEncoding middle last)
    (initial :
      PolytimeManyOne
        firstEncoding middleEncoding first middle)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform)
    (input : First) :
    (second.comp initial middleSize).transform input =
      second.transform (initial.transform input) :=
  rfl

end PolytimeManyOne

/-- A polynomial-time decision reduction carrying an explicit
source-restriction preservation theorem. -/
structure SourcePreservingManyOne
    {Source Target : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (source : Source → Prop) (target : Target → Prop)
    (sourceRestriction : Source → Prop)
    (targetRestriction : Target → Prop)
    extends
      PolytimeManyOne sourceEncoding targetEncoding source target where
  /-- Preservation of the declared source class. -/
  preserves :
    Preserves transform sourceRestriction targetRestriction

namespace SourcePreservingManyOne

/-- Source-preserving polynomial-time decision reductions compose under the
same explicit intermediate-size premise as their machine witnesses. -/
def comp
    {First Middle Last : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Prop}
    {middle : Middle → Prop}
    {last : Last → Prop}
    {firstRestriction : First → Prop}
    {middleRestriction : Middle → Prop}
    {lastRestriction : Last → Prop}
    (second :
      SourcePreservingManyOne
        middleEncoding lastEncoding middle last
        middleRestriction lastRestriction)
    (initial :
      SourcePreservingManyOne
        firstEncoding middleEncoding first middle
        firstRestriction middleRestriction)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform) :
    SourcePreservingManyOne
      firstEncoding lastEncoding first last
      firstRestriction lastRestriction where
  transform :=
    second.transform ∘ initial.transform
  correct input :=
    (second.correct (initial.transform input)).trans
      (initial.correct input)
  polytime :=
    Complexity.PolytimeComputable.comp
      second.polytime initial.polytime middleSize
  preserves :=
    Preserves.comp second.preserves initial.preserves

@[simp]
theorem comp_transform
    {First Middle Last : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Prop}
    {middle : Middle → Prop}
    {last : Last → Prop}
    {firstRestriction : First → Prop}
    {middleRestriction : Middle → Prop}
    {lastRestriction : Last → Prop}
    (second :
      SourcePreservingManyOne
        middleEncoding lastEncoding middle last
        middleRestriction lastRestriction)
    (initial :
      SourcePreservingManyOne
        firstEncoding middleEncoding first middle
        firstRestriction middleRestriction)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform)
    (input : First) :
    (second.comp initial middleSize).transform input =
      second.transform (initial.transform input) :=
  rfl

end SourcePreservingManyOne

end Decision

namespace Exact

/-- A parsimonious reduction: the target value is exactly the source value.
The common result type may be a natural count, an integer, or an exact
scalar presentation. -/
structure Parsimonious {Source : Type u} {Target : Type v}
    {Value : Type w}
    (source : Source → Value) (target : Target → Value) where
  /-- Construct the target instance. -/
  transform : Source → Target
  /-- Exact preservation of the counted/evaluated value. -/
  correct : ∀ input, target (transform input) = source input

namespace Parsimonious

/-- Identity parsimonious reduction. -/
def identity {Input : Type u} {Value : Type v}
    (problem : Input → Value) : Parsimonious problem problem where
  transform := id
  correct := fun _ => rfl

/-- Semantic composition of parsimonious reductions. -/
def comp {First : Type u} {Middle : Type v} {Last : Type w}
    {Value : Type x}
    {first : First → Value} {middle : Middle → Value}
    {last : Last → Value}
    (second : Parsimonious middle last)
    (initial : Parsimonious first middle) :
    Parsimonious first last where
  transform := second.transform ∘ initial.transform
  correct := fun input =>
    (second.correct (initial.transform input)).trans
      (initial.correct input)

end Parsimonious

/-- A parsimonious reduction with a standard bit-polynomial
instance transformation. -/
structure PolytimeParsimonious
    {Source Target Value : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (source : Source → Value) (target : Target → Value) where
  /-- Target-instance construction. -/
  transform : Source → Target
  /-- Exact value preservation. -/
  correct : ∀ input, target (transform input) = source input
  /-- Standard Turing-machine polynomial-time bound. -/
  polytime :
    Complexity.PolytimeComputable sourceEncoding targetEncoding transform

namespace PolytimeParsimonious

/-- Parsimonious polynomial-time reductions compose when the first
transformation carries an explicit polynomial output-size certificate. -/
def comp
    {First Middle Last Value : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Value}
    {middle : Middle → Value}
    {last : Last → Value}
    (second :
      PolytimeParsimonious
        middleEncoding lastEncoding middle last)
    (initial :
      PolytimeParsimonious
        firstEncoding middleEncoding first middle)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform) :
    PolytimeParsimonious
      firstEncoding lastEncoding first last where
  transform :=
    second.transform ∘ initial.transform
  correct input :=
    (second.correct (initial.transform input)).trans
      (initial.correct input)
  polytime :=
    Complexity.PolytimeComputable.comp
      second.polytime initial.polytime middleSize

@[simp]
theorem comp_transform
    {First Middle Last Value : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Value}
    {middle : Middle → Value}
    {last : Last → Value}
    (second :
      PolytimeParsimonious
        middleEncoding lastEncoding middle last)
    (initial :
      PolytimeParsimonious
        firstEncoding middleEncoding first middle)
    (middleSize :
      Complexity.PolynomialOutputSize
        firstEncoding middleEncoding initial.transform)
    (input : First) :
    (second.comp initial middleSize).transform input =
      second.transform (initial.transform input) :=
  rfl

end PolytimeParsimonious

/-- A value reduction with an explicit recovery map.  This covers nonzero
scalings and affine recoveries without baking division or field hypotheses
into the generic interface. -/
structure Recovery {Source : Type u} {Target : Type v}
    {SourceValue : Type w} {TargetValue : Type x}
    (source : Source → SourceValue) (target : Target → TargetValue) where
  /-- Construct the queried target instance. -/
  transform : Source → Target
  /-- Recover the source value from the input and target value. -/
  recover : Source → TargetValue → SourceValue
  /-- Exact recovery equation. -/
  correct :
    ∀ input, recover input (target (transform input)) = source input

namespace Recovery

/-- A parsimonious reduction is recoverable using the identity recovery
map. -/
def ofParsimonious {Source : Type u} {Target : Type v}
    {Value : Type w} {source : Source → Value} {target : Target → Value}
    (reduction : Parsimonious source target) :
    Recovery source target where
  transform := reduction.transform
  recover := fun _ value => value
  correct := reduction.correct

end Recovery

/-- A recoverable-value reduction for which both construction and recovery
have standard bit-polynomial implementations.  The encoding of the recovery
input is explicit so that no hidden pairing convention enters the theorem. -/
structure PolytimeRecovery
    {Source Target SourceValue TargetValue : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (recoveryInputEncoding : BitEncoding (Source × TargetValue))
    (sourceValueEncoding : BitEncoding SourceValue)
    (source : Source → SourceValue)
    (target : Target → TargetValue) where
  /-- Target-instance construction. -/
  transform : Source → Target
  /-- Recovery algorithm, presented on a pair to expose its input size. -/
  recover : Source × TargetValue → SourceValue
  /-- Exact recovery equation. -/
  correct :
    ∀ input, recover (input, target (transform input)) = source input
  /-- Bit-polynomial construction. -/
  transform_polytime :
    Complexity.PolytimeComputable sourceEncoding targetEncoding transform
  /-- Bit-polynomial recovery. -/
  recover_polytime :
    Complexity.PolytimeComputable recoveryInputEncoding
      sourceValueEncoding recover

/-- A finite-query exact reduction.  The recovery theorem explicitly feeds
the target value at each generated query to the recovery function.  This is
the semantic currency used later for interpolation reductions. -/
structure FiniteQuery {Source : Type u} {Target : Type v}
    {SourceValue : Type w} {TargetValue : Type x}
    (source : Source → SourceValue) (target : Target → TargetValue) where
  /-- Ordered target queries. -/
  queries : Source → List Target
  /-- Recover from the source input and ordered oracle answers. -/
  recover : Source → List TargetValue → SourceValue
  /-- Exact oracle/recovery equation. -/
  correct :
    ∀ input,
      recover input ((queries input).map target) = source input

/-- A polynomial-time parsimonious reduction preserving an explicit source
restriction. -/
structure SourcePreservingParsimonious
    {Source Target Value : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (source : Source → Value) (target : Target → Value)
    (sourceRestriction : Source → Prop)
    (targetRestriction : Target → Prop)
    extends
      PolytimeParsimonious sourceEncoding targetEncoding source target where
  /-- Preservation of planarity or another declared source property. -/
  preserves :
    Preserves transform sourceRestriction targetRestriction

end Exact

end Undec.Core.Holant.Reduction
