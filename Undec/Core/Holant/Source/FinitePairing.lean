module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Prod

/-!
# Finite fixed-point-free pairings

A fixed-point-free involution partitions a finite carrier into unordered
pairs.  This module exposes that elementary fact as an explicit
equivalence: choose the smaller point of each pair and record whether a
point is the smaller or larger endpoint.

The construction is deliberately independent of maps, diagrams, Euler
characteristic, and planarity.  Its principal consequence is the parity
fact needed to justify division by two in edge-count calculations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FinitePairing

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Canonical representatives of unordered pairs: the endpoint smaller
than its partner. -/
def LowerEndpoint (pairing : α → α) :=
  { point : α // point < pairing point }

/-- Every point of a finite fixed-point-free involution is uniquely a
Boolean choice of endpoint over the smaller member of its pair. -/
def boolProdLowerEndpointEquiv
    (pairing : α → α)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ point, pairing point ≠ point) :
    Bool × LowerEndpoint pairing ≃ α where
  toFun endpoint :=
    match endpoint.1 with
    | false => endpoint.2.val
    | true => pairing endpoint.2.val
  invFun point :=
    if hsmaller : point < pairing point then
      (false, ⟨point, hsmaller⟩)
    else
      (true,
        ⟨pairing point, by
          rw [hinvolutive point]
          exact
            lt_of_le_of_ne
              (le_of_not_gt hsmaller)
              (hfixedPointFree point)⟩)
  left_inv := by
    rintro ⟨larger, point, hsmaller⟩
    cases larger with
    | false =>
        simp [hsmaller]
    | true =>
        have hnotSmaller :
            ¬ pairing point < point :=
          not_lt_of_ge (le_of_lt hsmaller)
        simp [
          hnotSmaller,
          hinvolutive point
        ]
  right_inv := by
    intro point
    by_cases hsmaller : point < pairing point
    · simp [hsmaller]
    · simp [hsmaller, hinvolutive point]

/-- A finite linearly ordered carrier admitting a fixed-point-free
involution has even cardinality. -/
theorem even_card_of_involutive_fixedPointFree
    (pairing : α → α)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ point, pairing point ≠ point) :
    Even (Fintype.card α) := by
  letI : Finite (LowerEndpoint pairing) :=
    Finite.of_injective
      Subtype.val Subtype.val_injective
  letI : Fintype (LowerEndpoint pairing) :=
    Fintype.ofFinite _
  refine ⟨Fintype.card (LowerEndpoint pairing), ?_⟩
  have hcard :=
    Fintype.card_congr
      (boolProdLowerEndpointEquiv
        pairing hinvolutive hfixedPointFree)
  simpa [Fintype.card_prod, Nat.two_mul] using hcard.symm

end Undec.Core.Holant.Source.FinitePairing
