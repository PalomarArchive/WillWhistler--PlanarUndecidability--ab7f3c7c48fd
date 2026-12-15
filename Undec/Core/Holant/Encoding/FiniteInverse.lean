module

public import Mathlib.Data.List.Find

/-!
# Effective inverses from explicit finite enumerations

Searching a complete list of candidates gives a computable inverse to a
surjective map. The completeness and surjectivity arguments are proofs only;
the executable definition needs the list and decidable equality on the target.
-/

@[expose] public section

namespace Undec.Core.Holant

universe u v

/-- Search an explicit finite enumeration for the preimage of a value. -/
def listInverse {α : Type u} {β : Type v} [DecidableEq β]
    (candidates : List α) (hcomplete : ∀ source, source ∈ candidates)
    (function : α → β) (hsurjective : Function.Surjective function)
    (value : β) : α :=
  let found := candidates.find? (fun source => decide (function source = value))
  found.get (by
    apply List.find?_isSome.mpr
    obtain ⟨source, hsource⟩ := hsurjective value
    exact ⟨source, hcomplete source, by simp [hsource]⟩)

theorem listInverse_spec {α : Type u} {β : Type v} [DecidableEq β]
    (candidates : List α) (hcomplete : ∀ source, source ∈ candidates)
    (function : α → β) (hsurjective : Function.Surjective function)
    (value : β) :
    function (listInverse candidates hcomplete function hsurjective value) = value := by
  let found := candidates.find? (fun source => decide (function source = value))
  have hsome : found.isSome = true := by
    apply List.find?_isSome.mpr
    obtain ⟨source, hsource⟩ := hsurjective value
    exact ⟨source, hcomplete source, by simp [hsource]⟩
  cases hfound : found with
  | none => simp [hfound] at hsome
  | some source =>
      have hsource : function source = value := by
        have h := List.find?_some
          (p := fun source => decide (function source = value))
          (l := candidates) hfound
        simpa using h
      change function (found.get _) = value
      simp [hfound, hsource]

/-- A bijection with an effective inverse built by list search. -/
def listEquivOfBijective {α : Type u} {β : Type v} [DecidableEq β]
    (candidates : List α) (hcomplete : ∀ source, source ∈ candidates)
    (function : α → β) (hbijective : Function.Bijective function) :
    α ≃ β where
  toFun := function
  invFun := listInverse candidates hcomplete function hbijective.2
  left_inv source := by
    apply hbijective.1
    exact listInverse_spec candidates hcomplete function hbijective.2 (function source)
  right_inv value := listInverse_spec candidates hcomplete function hbijective.2 value

end Undec.Core.Holant
