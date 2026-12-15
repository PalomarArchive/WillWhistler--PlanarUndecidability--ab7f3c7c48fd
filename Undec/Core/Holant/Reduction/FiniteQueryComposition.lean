module

public import Undec.Core.Holant.Reduction.Basic
public import Mathlib.Data.List.SplitLengths

/-!
# Composition of semantic finite-query reductions

The second reduction is run on every ordered query of the first. Its query
lists are flattened; the recovery step splits the answer list by the same
ordered lengths. This file proves the exact recovery equation. Machine-time
and transcript-size certificates belong to the encoded reduction layer.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

universe u v w x y z

namespace FiniteQuery

/-- Compose two finite-query reductions, preserving the order of both
query lists. No complexity claim is made by this semantic construction. -/
def comp
    {First : Type u} {Middle : Type v} {Last : Type w}
    {FirstValue : Type x} {MiddleValue : Type y} {LastValue : Type z}
    {first : First → FirstValue}
    {middle : Middle → MiddleValue}
    {last : Last → LastValue}
    (second : FiniteQuery middle last)
    (initial : FiniteQuery first middle) :
    FiniteQuery first last where
  queries input := (initial.queries input).flatMap second.queries
  recover input answers :=
    initial.recover input
      (((initial.queries input).zip
        (((initial.queries input).map
          (fun query => (second.queries query).length)).splitLengths answers)).map
        (fun item => second.recover item.1 item.2))
  correct input := by
    have hsplit :
        (((initial.queries input).map
          (fun query => (second.queries query).length)).splitLengths
          (((initial.queries input).flatMap second.queries).map last)) =
        (initial.queries input).map
          (fun query => (second.queries query).map last) := by
      induction initial.queries input with
      | nil => rfl
      | cons query rest ih =>
          simp only [List.map_cons, List.flatMap_cons,
            List.map_append, List.splitLengths_cons]
          simp [ih]
    change initial.recover input
      (((initial.queries input).zip
        (((initial.queries input).map
          (fun query => (second.queries query).length)).splitLengths
          (((initial.queries input).flatMap second.queries).map last))).map
        (fun item => second.recover item.1 item.2)) = first input
    rw [hsplit]
    have hrecover :
        (((initial.queries input).zip
          ((initial.queries input).map
            (fun query => (second.queries query).map last))).map
          (fun item => second.recover item.1 item.2)) =
        (initial.queries input).map middle := by
      induction initial.queries input with
      | nil => rfl
      | cons query rest ih =>
          simp [ih, second.correct query]
    rw [hrecover]
    exact initial.correct input

@[simp] theorem comp_queries
    {First : Type u} {Middle : Type v} {Last : Type w}
    {FirstValue : Type x} {MiddleValue : Type y} {LastValue : Type z}
    {first : First → FirstValue}
    {middle : Middle → MiddleValue}
    {last : Last → LastValue}
    (second : FiniteQuery middle last)
    (initial : FiniteQuery first middle)
    (input : First) :
    (second.comp initial).queries input =
      (initial.queries input).flatMap second.queries :=
  rfl

end FiniteQuery

end Undec.Core.Holant.Reduction.Exact
