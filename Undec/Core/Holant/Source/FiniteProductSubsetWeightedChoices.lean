module

public import Undec.Core.Holant.Source.FiniteProductSubsetFibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Weighted choices of per-coordinate subsets

Fix the coordinates whose chosen subset is the entire finite set.
The remaining coordinates independently choose a proper subset. The
weighted sum therefore becomes a power of one local proper-subset sum.
This neutral lemma is the finite-product step of the diagonal series
identity; it does not refer to a graph or polynomial.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {E P R : Type*} [Fintype E] [Fintype P]
  [DecidableEq E] [DecidableEq P] [CommSemiring R]

def fullCoordinateSet (choices : E → Finset P) : Finset E :=
  Finset.univ.filter fun edge => choices edge = Finset.univ

def coordinateAllowedChoices (full : Finset E)
    (edge : E) : Finset (Finset P) :=
  if edge ∈ full then {Finset.univ}
  else Finset.univ.erase Finset.univ

omit [Fintype E] in
theorem mem_coordinateAllowedChoices_iff
    (full : Finset E) (edge : E) (choice : Finset P) :
    choice ∈ coordinateAllowedChoices full edge ↔
      (choice = Finset.univ ↔ edge ∈ full) := by
  by_cases hfull : edge ∈ full
  · simp [coordinateAllowedChoices, hfull]
  · simp [coordinateAllowedChoices, hfull]

theorem mem_pi_coordinateAllowedChoices_iff
    (full : Finset E) (choices : E → Finset P) :
    choices ∈ Fintype.piFinset
        (coordinateAllowedChoices full) ↔
      fullCoordinateSet choices = full := by
  classical
  rw [Fintype.mem_piFinset]
  constructor
  · intro hchoices
    ext edge
    simpa [fullCoordinateSet] using
      (mem_coordinateAllowedChoices_iff full edge (choices edge)).mp
        (hchoices edge)
  · intro hfull edge
    apply (mem_coordinateAllowedChoices_iff full edge (choices edge)).2
    have hmember := congrArg (fun s : Finset E => edge ∈ s) hfull
    simpa [fullCoordinateSet] using hmember

def coordinateChoiceWeight (w : Finset P → R)
    (choices : E → Finset P) : R :=
  ∏ edge : E,
    if choices edge = Finset.univ then 1 else w (choices edge)

/-- With the full coordinates fixed, every other coordinate
contributes one copy of the same local proper-subset sum. -/
theorem sum_coordinateChoiceWeight_fixed_full
    (w : Finset P → R) (full : Finset E) :
    (∑ choices : E → Finset P,
      if fullCoordinateSet choices = full then
        coordinateChoiceWeight w choices else 0) =
      (∑ choice ∈ (Finset.univ : Finset (Finset P)).erase Finset.univ,
        w choice) ^ (Fintype.card E - full.card) := by
  classical
  let proper : Finset (Finset P) :=
    (Finset.univ : Finset (Finset P)).erase Finset.univ
  let base : R := ∑ choice ∈ proper, w choice
  have hallowed :
      (Finset.univ : Finset (E → Finset P)).filter
        (fun choices => fullCoordinateSet choices = full) =
      Fintype.piFinset (coordinateAllowedChoices full) := by
    ext choices
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_pi_coordinateAllowedChoices_iff full choices).symm
  calc
    (∑ choices : E → Finset P,
      if fullCoordinateSet choices = full then
        coordinateChoiceWeight w choices else 0) =
      ∑ choices ∈ (Finset.univ : Finset (E → Finset P)).filter
          (fun choices => fullCoordinateSet choices = full),
        coordinateChoiceWeight w choices := by
          simp only [Finset.sum_filter]
    _ = ∑ choices ∈ Fintype.piFinset
          (coordinateAllowedChoices full),
        coordinateChoiceWeight w choices := by rw [hallowed]
    _ = ∏ edge : E,
          ∑ choice ∈ coordinateAllowedChoices full edge,
            (if choice = Finset.univ then (1 : R) else w choice) := by
          exact (Finset.prod_univ_sum
            (coordinateAllowedChoices full)
            (fun edge choice =>
              if choice = Finset.univ then (1 : R) else w choice)).symm
    _ = ∏ edge : E, if edge ∈ full then (1 : R) else base := by
          apply Finset.prod_congr rfl
          intro edge _
          by_cases hfull : edge ∈ full
          · simp [coordinateAllowedChoices, hfull]
          · simp only [coordinateAllowedChoices, hfull, ite_false]
            apply Finset.sum_congr rfl
            intro choice hchoice
            have hproper : choice ≠ Finset.univ :=
              (Finset.mem_erase.mp hchoice).1
            simp [hproper]
    _ = base ^ (Fintype.card E - full.card) := by
          rw [Finset.prod_ite]
          simp only [Finset.prod_const]
          rw [← Finset.sdiff_eq_filter]
          simp [Finset.card_sdiff]

/-- Regroup a weighted choice sum by the coordinates whose entire local
set was chosen. The parameter `f` can encode any graph statistic of those
full coordinates. -/
theorem sum_coordinateChoiceWeight_grouped
    (w : Finset P → R) (f : Finset E → R) :
    (∑ choices : E → Finset P,
      f (fullCoordinateSet choices) * coordinateChoiceWeight w choices) =
      ∑ full : Finset E,
        f full *
          (∑ choice ∈ (Finset.univ : Finset (Finset P)).erase Finset.univ,
            w choice) ^ (Fintype.card E - full.card) := by
  classical
  calc
    (∑ choices : E → Finset P,
      f (fullCoordinateSet choices) * coordinateChoiceWeight w choices) =
      ∑ choices : E → Finset P,
        ∑ full : Finset E,
          if fullCoordinateSet choices = full then
            f full * coordinateChoiceWeight w choices else 0 := by
              apply Finset.sum_congr rfl
              intro choices _
              simp
    _ = ∑ full : Finset E,
          ∑ choices : E → Finset P,
            if fullCoordinateSet choices = full then
              f full * coordinateChoiceWeight w choices else 0 := by
                rw [Finset.sum_comm]
    _ = ∑ full : Finset E,
          f full *
            (∑ choices : E → Finset P,
              if fullCoordinateSet choices = full then
                coordinateChoiceWeight w choices else 0) := by
              apply Finset.sum_congr rfl
              intro full _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro choices _
              split_ifs <;> simp
    _ = ∑ full : Finset E,
          f full *
            (∑ choice ∈ (Finset.univ : Finset (Finset P)).erase Finset.univ,
              w choice) ^ (Fintype.card E - full.card) := by
                apply Finset.sum_congr rfl
                intro full _
                rw [sum_coordinateChoiceWeight_fixed_full]

end Undec.Core.Holant.Source
