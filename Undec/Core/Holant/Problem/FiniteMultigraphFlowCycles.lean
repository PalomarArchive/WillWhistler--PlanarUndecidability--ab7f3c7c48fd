module

public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# Flow coefficient of one cycle

The rank hypotheses characterize a single cycle on named edge occurrences:
every proper edge subset is a forest, while the whole set has one circuit.
They include a one-edge loop and a two-edge parallel cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

private theorem neg_one_pow_card_complement
    {E : Type*} [DecidableEq E]
    (edges subset : Finset E) (hsubset : subset ⊆ edges) :
    (-1 : ℤ) ^ (edges.card - subset.card) =
      (-1 : ℤ) ^ edges.card * (-1 : ℤ) ^ subset.card := by
  have hle : subset.card ≤ edges.card := Finset.card_le_card hsubset
  have hcard : edges.card - subset.card + subset.card = edges.card :=
    Nat.sub_add_cancel hle
  have hproduct :
      (-1 : ℤ) ^ (edges.card - subset.card) *
          (-1 : ℤ) ^ subset.card = (-1 : ℤ) ^ edges.card := by
    rw [← pow_add, hcard]
  have hsquare : ((-1 : ℤ) ^ subset.card) *
      ((-1 : ℤ) ^ subset.card) = 1 := by
    rcases neg_one_pow_eq_or ℤ subset.card with h | h <;>
      rw [h] <;> norm_num
  calc
    (-1 : ℤ) ^ (edges.card - subset.card) =
        (-1 : ℤ) ^ (edges.card - subset.card) * 1 := by ring
    _ = (-1 : ℤ) ^ (edges.card - subset.card) *
          (((-1 : ℤ) ^ subset.card) *
            ((-1 : ℤ) ^ subset.card)) := by rw [hsquare]
    _ = (-1 : ℤ) ^ edges.card * (-1 : ℤ) ^ subset.card := by
      rw [← mul_assoc, hproduct]

/-- The alternating sign sum over all subsets of a nonempty edge set,
with exponents measured from the full edge set, is zero. -/
theorem sum_powerset_neg_one_pow_card_complement
    {E : Type*} [DecidableEq E] (edges : Finset E)
    (hne : edges.Nonempty) :
    (∑ subset ∈ edges.powerset,
      (-1 : ℤ) ^ (edges.card - subset.card)) = 0 := by
  calc
    (∑ subset ∈ edges.powerset,
      (-1 : ℤ) ^ (edges.card - subset.card)) =
        ∑ subset ∈ edges.powerset,
          (-1 : ℤ) ^ edges.card * (-1 : ℤ) ^ subset.card := by
            apply Finset.sum_congr rfl
            intro subset hsubset
            exact neg_one_pow_card_complement edges subset
              (Finset.mem_powerset.mp hsubset)
    _ = (-1 : ℤ) ^ edges.card *
          (∑ subset ∈ edges.powerset,
            (-1 : ℤ) ^ subset.card) := by rw [Finset.mul_sum]
    _ = 0 := by
      rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hne]
      ring

/-- A nonempty named cycle has flow coefficient `q − 1`. The rank
conditions permit loops and parallel edges and do not choose an
orientation or a graph representation. -/
theorem flowSupportCoefficient_singleCycle
    {E : Type*} [DecidableEq E]
    (q : ℤ) (rank : Finset E → ℕ) (edges : Finset E)
    (hne : edges.Nonempty)
    (hproper : ∀ subset ⊆ edges, subset ≠ edges →
      rank subset = subset.card)
    (hfull : rank edges + 1 = edges.card) :
    flowSupportCoefficient q rank edges = q - 1 := by
  classical
  have hsum := sum_powerset_neg_one_pow_card_complement edges hne
  have hcoeff :
      flowSupportCoefficient q rank edges =
        (∑ subset ∈ edges.powerset,
          (-1 : ℤ) ^ (edges.card - subset.card)) + q - 1 := by
    unfold flowSupportCoefficient
    calc
      (∑ subset ∈ edges.powerset,
        (-1 : ℤ) ^ (edges.card - subset.card) *
          q ^ (subset.card - rank subset)) =
        ∑ subset ∈ edges.powerset,
          ((-1 : ℤ) ^ (edges.card - subset.card) +
            if subset = edges then q - 1 else 0) := by
              apply Finset.sum_congr rfl
              intro subset hsubset
              by_cases heq : subset = edges
              · subst subset
                have hdegree : edges.card - rank edges = 1 := by
                  omega
                simp [hdegree]
              · have hrank := hproper subset
                  (Finset.mem_powerset.mp hsubset) heq
                rw [hrank]
                simp [heq]
      _ = (∑ subset ∈ edges.powerset,
            (-1 : ℤ) ^ (edges.card - subset.card)) +
          ∑ subset ∈ edges.powerset,
            if subset = edges then q - 1 else 0 := by
              rw [Finset.sum_add_distrib]
      _ = (∑ subset ∈ edges.powerset,
            (-1 : ℤ) ^ (edges.card - subset.card)) + q - 1 := by
              simp
              ring
  rw [hcoeff, hsum]
  ring

private theorem powerset_union_eq_image_prod
    {E : Type*} [DecidableEq E] (left right : Finset E) :
    (left ∪ right).powerset =
      (left.powerset ×ˢ right.powerset).image
        (fun pair => pair.1 ∪ pair.2) := by
  ext subset
  constructor
  · intro hsubset
    have hle : subset ⊆ left ∪ right :=
      Finset.mem_powerset.mp hsubset
    refine Finset.mem_image.mpr
      ⟨(subset ∩ left, subset ∩ right), ?_, ?_⟩
    · simp
    · simp only
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hle
  · intro himage
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp himage
    have ha : a ⊆ left := Finset.mem_powerset.mp
      (Finset.mem_product.mp hab).1
    have hb : b ⊆ right := Finset.mem_powerset.mp
      (Finset.mem_product.mp hab).2
    exact Finset.mem_powerset.mpr (Finset.union_subset_union ha hb)

private theorem union_injective_on_disjoint_powersets
    {E : Type*} [DecidableEq E] (left right : Finset E)
    (hdisjoint : Disjoint left right) :
    Set.InjOn (fun pair : Finset E × Finset E => pair.1 ∪ pair.2)
      ↑(left.powerset ×ˢ right.powerset) := by
  intro first hfirst second hsecond hunion
  have hf := Finset.mem_product.mp hfirst
  have hs := Finset.mem_product.mp hsecond
  have hfa : first.1 ⊆ left := Finset.mem_powerset.mp hf.1
  have hfb : first.2 ⊆ right := Finset.mem_powerset.mp hf.2
  have hsa : second.1 ⊆ left := Finset.mem_powerset.mp hs.1
  have hsb : second.2 ⊆ right := Finset.mem_powerset.mp hs.2
  have hrecoverLeft (a b : Finset E)
      (ha : a ⊆ left) (hb : b ⊆ right) :
      (a ∪ b) ∩ left = a := by
    ext edge
    constructor
    · intro hmem
      obtain ⟨hunion, hleft⟩ := Finset.mem_inter.mp hmem
      rcases Finset.mem_union.mp hunion with hmem | hmem
      · exact hmem
      · exact False.elim
          ((Finset.disjoint_left.mp hdisjoint) hleft (hb hmem))
    · intro hmem
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ hmem, ha hmem⟩
  have hrecoverRight (a b : Finset E)
      (ha : a ⊆ left) (hb : b ⊆ right) :
      (a ∪ b) ∩ right = b := by
    ext edge
    constructor
    · intro hmem
      obtain ⟨hunion, hright⟩ := Finset.mem_inter.mp hmem
      rcases Finset.mem_union.mp hunion with hmem | hmem
      · exact False.elim
          ((Finset.disjoint_left.mp hdisjoint) (ha hmem) hright)
      · exact hmem
    · intro hmem
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ hmem, hb hmem⟩
  apply Prod.ext
  · exact (hrecoverLeft first.1 first.2 hfa hfb).symm.trans
      ((congrArg (· ∩ left) hunion).trans
        (hrecoverLeft second.1 second.2 hsa hsb))
  · exact (hrecoverRight first.1 first.2 hfa hfb).symm.trans
      ((congrArg (· ∩ right) hunion).trans
        (hrecoverRight second.1 second.2 hsa hsb))

/-- The flow coefficient factors across disjoint edge sets when
cycle nullity adds for every pair of selected subsets. No graph
isomorphism or flow-group presentation is required. -/
theorem flowSupportCoefficient_union_of_nullity_add
    {E : Type*} [DecidableEq E]
    (q : ℤ) (rank : Finset E → ℕ)
    (left right : Finset E) (hdisjoint : Disjoint left right)
    (hnullity : ∀ a ⊆ left, ∀ b ⊆ right,
      (a ∪ b).card - rank (a ∪ b) =
        (a.card - rank a) + (b.card - rank b)) :
    flowSupportCoefficient q rank (left ∪ right) =
      flowSupportCoefficient q rank left *
        flowSupportCoefficient q rank right := by
  classical
  unfold flowSupportCoefficient
  rw [powerset_union_eq_image_prod]
  rw [Finset.sum_image
    (union_injective_on_disjoint_powersets left right hdisjoint)]
  rw [Finset.sum_product]
  have hterm (a b : Finset E) (ha : a ⊆ left)
      (hb : b ⊆ right) :
      (-1 : ℤ) ^ ((left ∪ right).card - (a ∪ b).card) *
          q ^ ((a ∪ b).card - rank (a ∪ b)) =
        ((-1 : ℤ) ^ (left.card - a.card) *
          q ^ (a.card - rank a)) *
          ((-1 : ℤ) ^ (right.card - b.card) *
            q ^ (b.card - rank b)) := by
    have hab : Disjoint a b :=
      hdisjoint.mono ha hb
    have hwhole := Finset.card_union_of_disjoint hdisjoint
    have hpart := Finset.card_union_of_disjoint hab
    have hleLeft : a.card ≤ left.card := Finset.card_le_card ha
    have hleRight : b.card ≤ right.card := Finset.card_le_card hb
    have hsign :
        (left ∪ right).card - (a ∪ b).card =
          (left.card - a.card) + (right.card - b.card) := by
      omega
    rw [hsign, hnullity a ha b hb, pow_add, pow_add]
    ring
  calc
    (∑ a ∈ left.powerset,
      ∑ b ∈ right.powerset,
        (-1 : ℤ) ^ ((left ∪ right).card - (a ∪ b).card) *
          q ^ ((a ∪ b).card - rank (a ∪ b))) =
      ∑ a ∈ left.powerset,
        ∑ b ∈ right.powerset,
          ((-1 : ℤ) ^ (left.card - a.card) *
            q ^ (a.card - rank a)) *
            ((-1 : ℤ) ^ (right.card - b.card) *
              q ^ (b.card - rank b)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hterm a b
          (Finset.mem_powerset.mp ha)
          (Finset.mem_powerset.mp hb)
    _ = (∑ a ∈ left.powerset,
          (-1 : ℤ) ^ (left.card - a.card) *
            q ^ (a.card - rank a)) *
        (∑ b ∈ right.powerset,
          (-1 : ℤ) ^ (right.card - b.card) *
            q ^ (b.card - rank b)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm

end Undec.Core.Holant.Problem
