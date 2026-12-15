module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthJoinOrder
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinPlanar
public import Undec.Core.Holant.Source.MapFiniteCornerJoinPredicateInvariant

/-!
# Fixed initial crossing-block labels

The first 740 darts of the literal forest belong to crossing zero,
the next 740 to crossing one, and so on; all appended prism darts get
one terminal label. The initial component relation preserves this
label, by separation at every crossing cut. The label supplies an
invariant predicate for a selected south-column cut.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram

def crossingBlockLabel
    (requests : List ((ℕ × ℕ) × Bool))
    (dart : Fin (literalCellForestCode requests).dartCount) : ℕ :=
  min (dart.val / 740) requests.length

theorem crossingBlockLabel_le
    (requests : List ((ℕ × ℕ) × Bool))
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingBlockLabel requests dart ≤ requests.length :=
  Nat.min_le_right _ _

theorem crossingBlockLabel_lt_cut_iff
    (requests : List ((ℕ × ℕ) × Bool))
    (dart : Fin (literalCellForestCode requests).dartCount)
    (cut : ℕ) (hcut : cut ≤ requests.length) :
    crossingBlockLabel requests dart < cut ↔ dart.val < 740 * cut := by
  unfold crossingBlockLabel
  omega

/-- Different initial labels are in different components, including
the terminal prism label. -/
theorem crossingBlockLabel_eq_of_connected
    (requests : List ((ℕ × ℕ) × Bool))
    (first second : Fin (literalCellForestCode requests).dartCount)
    (hconnected :
      ((literalCellForestCode requests).componentPermutationSystem
        (literalCellForestCode_wellFormed requests)).Connected
          first second) :
    crossingBlockLabel requests first =
      crossingBlockLabel requests second := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let cut := crossingBlockLabel requests first + 1
    have hcut : cut ≤ requests.length := by
      have hbound := crossingBlockLabel_le requests second
      omega
    have hfirst : first.val < 740 * cut :=
      (crossingBlockLabel_lt_cut_iff requests first cut hcut).mp
        (by omega)
    have hsecond : 740 * cut ≤ second.val := by
      have hiff := crossingBlockLabel_lt_cut_iff requests second cut hcut
      omega
    exact (literalCellForestCode_notConnected_crossingCut
      requests cut hcut first second hfirst hsecond) hconnected
  · let cut := crossingBlockLabel requests second + 1
    have hcut : cut ≤ requests.length := by
      have hbound := crossingBlockLabel_le requests first
      omega
    have hsecond : second.val < 740 * cut :=
      (crossingBlockLabel_lt_cut_iff requests second cut hcut).mp
        (by omega)
    have hfirst : 740 * cut ≤ first.val := by
      have hiff := crossingBlockLabel_lt_cut_iff requests first cut hcut
      omega
    have hnot := literalCellForestCode_notConnected_crossingCut
      requests cut hcut second first hsecond hfirst
    exact hnot hconnected.symm

theorem crossingBlockLabel_rotation
    (requests : List ((ℕ × ℕ) × Bool))
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingBlockLabel requests
        ((literalCellForestCode requests).rotation dart) =
      crossingBlockLabel requests dart := by
  apply crossingBlockLabel_eq_of_connected requests
  exact (Relation.EqvGen.rel dart _ (Or.inl rfl)).symm

theorem crossingBlockLabel_pairing
    (requests : List ((ℕ × ℕ) × Bool))
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingBlockLabel requests
        ((literalCellForestCode requests).pairing dart) =
      crossingBlockLabel requests dart := by
  apply crossingBlockLabel_eq_of_connected requests
  exact (Relation.EqvGen.rel dart _ (Or.inr rfl)).symm

def crossingSouthColumnCut
    (requests : List ((ℕ × ℕ) × Bool))
    (column row : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) : Prop :=
  let block := crossingBlockLabel requests dart
  if hblock : block < requests.length then
    southColumnCut column row requests[block].1
  else False

theorem crossingSouthColumnCut_congr_label
    (requests : List ((ℕ × ℕ) × Bool))
    (column row : ℕ)
    (first second : Fin (literalCellForestCode requests).dartCount)
    (hlabel : crossingBlockLabel requests first =
      crossingBlockLabel requests second) :
    crossingSouthColumnCut requests column row first ↔
      crossingSouthColumnCut requests column row second := by
  simp only [crossingSouthColumnCut, hlabel]

theorem crossingSouthColumnCut_rotation
    (requests : List ((ℕ × ℕ) × Bool))
    (column row : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingSouthColumnCut requests column row
        ((literalCellForestCode requests).rotation dart) ↔
      crossingSouthColumnCut requests column row dart :=
  crossingSouthColumnCut_congr_label requests column row _ _
    (crossingBlockLabel_rotation requests dart)

theorem crossingSouthColumnCut_pairing
    (requests : List ((ℕ × ℕ) × Bool))
    (column row : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingSouthColumnCut requests column row
        ((literalCellForestCode requests).pairing dart) ↔
      crossingSouthColumnCut requests column row dart :=
  crossingSouthColumnCut_congr_label requests column row _ _
    (crossingBlockLabel_pairing requests dart)

/-- Every dart in a crossing's fixed 740-dart interval has precisely
that crossing's list index as its label. -/
theorem crossingBlockLabel_of_interval
    (requests : List ((ℕ × ℕ) × Bool))
    (index : ℕ) (hindex : index < requests.length)
    (offset : ℕ) (hoffset : offset < 740)
    (dart : Fin (literalCellForestCode requests).dartCount)
    (hdart : dart.val = 740 * index + offset) :
    crossingBlockLabel requests dart = index := by
  unfold crossingBlockLabel
  omega

theorem crossingSouthColumnCut_of_interval
    (requests : List ((ℕ × ℕ) × Bool))
    (column row index : ℕ) (hindex : index < requests.length)
    (offset : ℕ) (hoffset : offset < 740)
    (dart : Fin (literalCellForestCode requests).dartCount)
    (hdart : dart.val = 740 * index + offset) :
    crossingSouthColumnCut requests column row dart ↔
      southColumnCut column row requests[index].1 := by
  have hlabel := crossingBlockLabel_of_interval
    requests index hindex offset hoffset dart hdart
  simp [crossingSouthColumnCut, hlabel, hindex]

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
