module

public import Undec.Core.Holant.Problem.PlanarPottsRadialInInnerOrbitCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedConnected

/-!
# The single incoming outer boundary orbit

The inner four-cycle chart covers precisely the slots away from the
four sides of the radial tile. The remaining boundary slots are
linked in four runs, with each run joined to the next at a corner.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical

private theorem inSameCycle_of_step
    {α : Type*} (permutation : Equiv.Perm α)
    {source target : α} (h : permutation source = target) :
    permutation.SameCycle source target := by
  rw [← h]
  exact (Equiv.Perm.sameCycle_apply_right).2
    (Equiv.Perm.SameCycle.refl permutation source)

theorem radialTileInInner_rowZero
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : 0 < band.val) (hposition : 0 < position.val) :
    radialTileInInner k hk (band, (0, position)) := by
  let a : Fin (k - 1) := ⟨band.val - 1, by omega⟩
  let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
  refine ⟨((a,b),0), ?_⟩
  apply Prod.ext
  · apply Fin.ext
    change band.val - 1 + 1 = band.val
    omega
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega

theorem radialTileInInner_rowTwo
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : 0 < band.val) (hposition : 0 < position.val) :
    radialTileInInner k hk (band, (2, position)) := by
  let a : Fin (k - 1) := ⟨band.val - 1, by omega⟩
  let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
  refine ⟨((a,b),1), ?_⟩
  apply Prod.ext
  · apply Fin.ext
    change band.val - 1 + 1 = band.val
    omega
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega

theorem radialTileInInner_rowOne
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : band.val + 1 < k)
    (hposition : position.val + 1 < k) :
    radialTileInInner k hk (band, (1, position)) := by
  let a : Fin (k - 1) := ⟨band.val, by omega⟩
  let b : Fin (k - 1) := ⟨position.val, by omega⟩
  exact ⟨((a,b),2), rfl⟩

theorem radialTileInInner_rowThree
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : band.val + 1 < k)
    (hposition : 0 < position.val) :
    radialTileInInner k hk (band, (3, position)) := by
  let a : Fin (k - 1) := ⟨band.val, by omega⟩
  let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
  refine ⟨((a,b),3), ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega

/-- The first slot of the first row and band, used to identify the outer orbit. -/
def radialTileInOuterBase (k : ℕ) (hk : 0 < k) :
    RadialTileSlot k :=
  (⟨0, hk⟩, (0, ⟨0, hk⟩))

/-- The first row-zero slot in every band lies on the outer orbit. -/
theorem radialTileInOuter_rowZero_zero_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (band, (0, ⟨0, hk⟩)) := by
  let permutation := radialTileInBlueReturnSlot k hk
  cases k with
  | zero => omega
  | succ n =>
      induction band using Fin.induction with
      | zero =>
          exact Equiv.Perm.SameCycle.refl permutation _
      | succ previous ih =>
          let lower : Fin (n + 1) := previous.castSucc
          have hnonfinal : lower.val + 1 < n + 1 := by
            dsimp [lower]
            have := previous.isLt
            omega
          have hnext :
              (⟨lower.val + 1, hnonfinal⟩ : Fin (n + 1)) =
                previous.succ := Fin.ext rfl
          have hstep1 := inSameCycle_of_step permutation
            (radialTileInReturn_rowZero_zero (n + 1) hk lower)
          have hstep2 := inSameCycle_of_step permutation
            (radialTileInReturn_rowTwo_zero_nonfinalBand
              (n + 1) hk lower hnonfinal)
          have hreach : permutation.SameCycle
              (lower, (0, ⟨0, hk⟩))
              (previous.succ, (0, ⟨0, hk⟩)) := by
            simpa only [hnext] using hstep1.trans hstep2
          exact ih.trans hreach

/-- The final band's row-one boundary slots all lie on the outer
orbit, moving forward through row-three positive slots. -/
theorem radialTileInOuter_rowOne_finalBand_reachable
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (⟨k - 1, by omega⟩, (1, position)) := by
  let permutation := radialTileInBlueReturnSlot k hk
  let finalBand : Fin k := ⟨k - 1, by omega⟩
  cases k with
  | zero => omega
  | succ n =>
      induction position using Fin.induction with
      | zero =>
          have hbase := radialTileInOuter_rowZero_zero_reachable
            (n + 1) hk finalBand
          have hstep1 := inSameCycle_of_step permutation
            (radialTileInReturn_rowZero_zero (n + 1) hk finalBand)
          have hstep2 := inSameCycle_of_step permutation
            (radialTileInReturn_rowTwo_zero_finalBand
              (n + 1) hk finalBand rfl)
          exact hbase.trans (hstep1.trans hstep2)
      | succ previous ih =>
          let lower : Fin (n + 1) := previous.castSucc
          have hposition : lower.val + 1 < n + 1 := by
            dsimp [lower]
            have := previous.isLt
            omega
          let b : Fin n := ⟨lower.val, by omega⟩
          have hlower :
              (⟨b.val, by have := b.isLt; omega⟩ : Fin (n + 1)) =
                lower := Fin.ext rfl
          have hnext :
              (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin (n + 1)) =
                previous.succ := Fin.ext rfl
          have hstep1 : permutation.SameCycle
              (finalBand, (1, lower))
              (finalBand, (3, previous.succ)) := by
            apply inSameCycle_of_step
            simpa only [hlower, hnext] using
              radialTileInReturn_rowOne_regular
                (n + 1) hk finalBand b
          have hpositive : 0 < (previous.succ : Fin (n + 1)).val := by
            simp
          have hstep2 := inSameCycle_of_step permutation
            (radialTileInReturn_rowThree_positive_finalBand
              (n + 1) hk finalBand previous.succ rfl hpositive)
          exact ih.trans (hstep1.trans hstep2)

/-- Every row-three position-zero boundary port lies on the outer
orbit, descending from the final band. -/
theorem radialTileInOuter_rowThree_zero_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (band, (3, ⟨0, hk⟩)) := by
  let permutation := radialTileInBlueReturnSlot k hk
  cases k with
  | zero => omega
  | succ n =>
      induction band using Fin.reverseInduction with
      | last =>
          have hbase := radialTileInOuter_rowOne_finalBand_reachable
            (n + 1) hk (⟨n, by omega⟩ : Fin (n + 1))
          have hstep := inSameCycle_of_step permutation
            (radialTileInReturn_rowOne_last
              (n + 1) hk (Fin.last n))
          exact hbase.trans hstep
      | cast previous ih =>
          let lower : Fin (n + 1) := previous.castSucc
          let next : Fin (n + 1) := previous.succ
          have hnext : 0 < next.val := by
            simp [next]
          have hprev :
              (⟨next.val - 1, by omega⟩ : Fin (n + 1)) =
                lower := by
            apply Fin.ext
            change previous.val + 1 - 1 = previous.val
            omega
          have hstep1 : permutation.SameCycle
              (next, (3, ⟨0, hk⟩))
              (lower, (1, ⟨n, by omega⟩)) := by
            apply inSameCycle_of_step
            simpa only [hprev, Nat.succ_sub_one] using
              radialTileInReturn_rowThree_zero_laterBand
                (n + 1) hk next hnext
          have hstep2 := inSameCycle_of_step permutation
            (radialTileInReturn_rowOne_last
              (n + 1) hk lower)
          exact ih.trans (hstep1.trans hstep2)

/-- The first band's row-zero boundary slots all lie on the outer
orbit, descending from its last position. -/
theorem radialTileInOuter_rowZero_firstBand_reachable
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (⟨0, hk⟩, (0, position)) := by
  let permutation := radialTileInBlueReturnSlot k hk
  cases k with
  | zero => omega
  | succ n =>
      induction position using Fin.reverseInduction with
      | last =>
          have hbase := radialTileInOuter_rowThree_zero_reachable
            (n + 1) hk (⟨0, hk⟩ : Fin (n + 1))
          have hstep := inSameCycle_of_step permutation
            (radialTileInReturn_rowThree_zero_firstBand
              (n + 1) hk)
          exact hbase.trans hstep
      | cast previous ih =>
          let lower : Fin (n + 1) := previous.castSucc
          let next : Fin (n + 1) := previous.succ
          have hpositive : 0 < next.val := by simp [next]
          have hprev :
              (⟨next.val - 1, by omega⟩ : Fin (n + 1)) =
                lower := by
            apply Fin.ext
            change previous.val + 1 - 1 = previous.val
            omega
          have hstep1 := inSameCycle_of_step permutation
            (radialTileInReturn_rowZero_firstBand
              (n + 1) hk next)
          have hstep2 : permutation.SameCycle
              (⟨0, hk⟩, (2, next))
              (⟨0, hk⟩, (0, lower)) := by
            apply inSameCycle_of_step
            simpa only [hprev] using
              radialTileInReturn_rowTwo_firstBand_positive
                (n + 1) hk next hpositive
          exact ih.trans (hstep1.trans hstep2)

private theorem radialTileInOuter_rowTwo_zero_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (band, (2, ⟨0, hk⟩)) :=
  (radialTileInOuter_rowZero_zero_reachable k hk band).trans
    (inSameCycle_of_step _
      (radialTileInReturn_rowZero_zero k hk band))

private theorem radialTileInOuter_rowTwo_firstBand_reachable
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (⟨0, hk⟩, (2, position)) :=
  (radialTileInOuter_rowZero_firstBand_reachable k hk position).trans
    (inSameCycle_of_step _
      (radialTileInReturn_rowZero_firstBand k hk position))

private theorem radialTileInOuter_rowOne_last_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (band, (1, ⟨k - 1, by omega⟩)) :=
  (radialTileInOuter_rowThree_zero_reachable k hk band).trans
    (inSameCycle_of_step _
      (radialTileInReturn_rowOne_last k hk band)).symm

private theorem radialTileInOuter_rowThree_finalBand_positive_reachable
    (k : ℕ) (hk : 0 < k)
    (position : Fin k) (hposition : 0 < position.val) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk)
      (⟨k - 1, by omega⟩, (3, position)) := by
  let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
  have hprevious :
      (⟨b.val, by have := b.isLt; omega⟩ : Fin k) =
        ⟨position.val - 1, by omega⟩ := Fin.ext rfl
  have hnext :
      (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
        position := by
    apply Fin.ext
    change position.val - 1 + 1 = position.val
    omega
  have hbase := radialTileInOuter_rowOne_finalBand_reachable
    k hk (⟨position.val - 1, by omega⟩ : Fin k)
  have hstep : (radialTileInBlueReturnSlot k hk).SameCycle
      (⟨k - 1, by omega⟩, (1, ⟨position.val - 1, by omega⟩))
      (⟨k - 1, by omega⟩, (3, position)) := by
    apply inSameCycle_of_step
    simpa only [hprevious, hnext] using
      radialTileInReturn_rowOne_regular k hk
        (⟨k - 1, by omega⟩ : Fin k) b
  exact hbase.trans hstep

/-- Every slot outside the interior four-cycle chart lies on the
same outer orbit. -/
theorem radialTileInOuter_reachable
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k)
    (houter : ¬radialTileInInner k hk slot) :
    (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk) slot := by
  obtain ⟨band, row, position⟩ := slot
  fin_cases row
  · change ¬radialTileInInner k hk
        (band, (0, position)) at houter
    change (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk) (band, (0, position))
    by_cases hband : band.val = 0
    · have hbandEq : band = ⟨0, hk⟩ := Fin.ext hband
      rw [hbandEq]
      exact radialTileInOuter_rowZero_firstBand_reachable
        k hk position
    · by_cases hposition : position.val = 0
      · have hpositionEq : position = ⟨0, hk⟩ := Fin.ext hposition
        rw [hpositionEq]
        exact radialTileInOuter_rowZero_zero_reachable
          k hk band
      · exact False.elim (houter
          (radialTileInInner_rowZero k hk band position
            (by omega) (by omega)))
  · change ¬radialTileInInner k hk
        (band, (1, position)) at houter
    change (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk) (band, (1, position))
    by_cases hband : band.val + 1 < k
    · by_cases hposition : position.val + 1 < k
      · exact False.elim (houter
          (radialTileInInner_rowOne k hk band position
            hband hposition))
      · have hlast : position = ⟨k - 1, by omega⟩ :=
          Fin.ext (by
            change position.val = k - 1
            have := position.isLt
            omega)
        rw [hlast]
        exact radialTileInOuter_rowOne_last_reachable
          k hk band
    · have hlast : band = ⟨k - 1, by omega⟩ :=
        Fin.ext (by
          change band.val = k - 1
          have := band.isLt
          omega)
      rw [hlast]
      exact radialTileInOuter_rowOne_finalBand_reachable
        k hk position
  · change ¬radialTileInInner k hk
        (band, (2, position)) at houter
    change (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk) (band, (2, position))
    by_cases hband : band.val = 0
    · have hbandEq : band = ⟨0, hk⟩ := Fin.ext hband
      rw [hbandEq]
      exact radialTileInOuter_rowTwo_firstBand_reachable
        k hk position
    · by_cases hposition : position.val = 0
      · have hpositionEq : position = ⟨0, hk⟩ := Fin.ext hposition
        rw [hpositionEq]
        exact radialTileInOuter_rowTwo_zero_reachable
          k hk band
      · exact False.elim (houter
          (radialTileInInner_rowTwo k hk band position
            (by omega) (by omega)))
  · change ¬radialTileInInner k hk
        (band, (3, position)) at houter
    change (radialTileInBlueReturnSlot k hk).SameCycle
      (radialTileInOuterBase k hk) (band, (3, position))
    by_cases hposition : position.val = 0
    · have hpositionEq : position = ⟨0, hk⟩ := Fin.ext hposition
      rw [hpositionEq]
      exact radialTileInOuter_rowThree_zero_reachable
        k hk band
    · by_cases hband : band.val + 1 < k
      · exact False.elim (houter
          (radialTileInInner_rowThree k hk band position
            hband (by omega)))
      · have hlast : band = ⟨k - 1, by omega⟩ :=
          Fin.ext (by
            change band.val = k - 1
            have := band.isLt
            omega)
        rw [hlast]
        exact radialTileInOuter_rowThree_finalBand_positive_reachable
          k hk position (by omega)

theorem radialTileInOuterBase_not_inner
    (k : ℕ) (hk : 0 < k) :
    ¬radialTileInInner k hk
      (radialTileInOuterBase k hk) := by
  rintro ⟨⟨⟨a,b⟩,phase⟩, hslot⟩
  fin_cases phase <;>
    simp [radialTileInInnerSlot, radialTileInOuterBase] at hslot

/-- The complement of the interior chart is exactly one incoming
return orbit. -/
theorem radialTileInOuter_orbitCount_one
    (k : ℕ) (hk : 0 < k) :
    orbitCount ((radialTileInBlueReturnSlot k hk).subtypePerm
      (fun slot => not_congr (radialTileInInner_invariant k hk slot)) :
      Equiv.Perm {slot // ¬radialTileInInner k hk slot}) = 1 := by
  let permutation := radialTileInBlueReturnSlot k hk
  let outerPermutation :
      Equiv.Perm {slot // ¬radialTileInInner k hk slot} :=
    permutation.subtypePerm
      (fun slot => not_congr (radialTileInInner_invariant k hk slot))
  let base : {slot // ¬radialTileInInner k hk slot} :=
    ⟨radialTileInOuterBase k hk,
      radialTileInOuterBase_not_inner k hk⟩
  have hreach (point : {slot // ¬radialTileInInner k hk slot}) :
      outerPermutation.SameCycle base point := by
    apply Equiv.Perm.sameCycle_subtypePerm.mpr
    exact radialTileInOuter_reachable k hk point.val point.property
  have hcount := orbitCount_eq_natCard_label
    outerPermutation (fun _ => (() : Unit))
    (by
      intro first second
      constructor
      · intro _
        rfl
      · intro _
        exact (hreach first).symm.trans (hreach second))
    (by intro _; exact ⟨base, rfl⟩)
  simpa using hcount

/-- The incoming blue first return has `(k−1)²` interior cycles and
one outer boundary cycle. -/
theorem radialTileInBlueReturnSlot_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialTileInBlueReturnSlot k hk) =
      (k - 1) * (k - 1) + 1 := by
  let permutation := radialTileInBlueReturnSlot k hk
  let predicate := radialTileInInner k hk
  have hconstant (first second : RadialTileSlot k)
      (hsame : permutation.SameCycle first second) :
      predicate first ↔ predicate second :=
    permutation_predicate_constant_on_orbit
      permutation predicate
      (radialTileInInner_invariant k hk)
      first second hsame
  have hcount := orbitCount_eq_restriction_add_complement
    permutation predicate (radialTileInInner_invariant k hk)
    hconstant
  rw [radialTileInInner_orbitCount k hk,
    radialTileInOuter_orbitCount_one k hk] at hcount
  exact hcount

/-- The incoming part of the full radial tile contributes
`(k−1)²+1` face orbits. -/
theorem radialTileInBlueReturn_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialTileInBlueReturn k hk) =
      (k - 1) * (k - 1) + 1 := by
  let equivalence := radialTileVertexLabelEquiv k hk
  have hintertwines (label : RadialTileVertexLabel k) :
      equivalence (radialTileInBlueReturn k hk label) =
        radialTileInBlueReturnSlot k hk (equivalence label) := by
    simp [equivalence, radialTileInBlueReturnSlot]
  exact (orbitCount_conj_equiv equivalence hintertwines).trans
    (radialTileInBlueReturnSlot_orbitCount k hk)

/-- The full radial tile has the face count required by Euler's
plane-map equation, for every positive width. -/
theorem radialTileProofMapCode_faceCount_allWidth
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).faceCount =
      2 * k * k - 2 * k + 2 := by
  rw [radialTileProofMapCode_faceCount_eq_returnOrbitCounts,
    radialTileOutBlueReturn_orbitCount,
    radialTileInBlueReturn_orbitCount]
  have hpred : k - 1 + 1 = k := by omega
  have hbound : 2 * k ≤ 2 * k * k := by nlinarith
  have hmul1 : (k - 1) * k + k = k * k := by
    calc
      (k - 1) * k + k = ((k - 1) + 1) * k := by ring
      _ = k * k := by rw [hpred]
  have hmul2 : (k - 1) * (k - 1) + (k - 1) =
      (k - 1) * k := by
    calc
      (k - 1) * (k - 1) + (k - 1) =
          (k - 1) * ((k - 1) + 1) := by ring
      _ = (k - 1) * k := by rw [hpred]
  have htwice : 2 * k * k = k * k + k * k := by ring
  have hsub := Nat.sub_add_cancel hbound
  omega

/-- The full radial tile's numbered map is planar at every positive
width. -/
theorem radialTileProofMapCode_isPlane_allWidth
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).IsPlane :=
  radialTileProofMapCode_isPlane_of_faceCount k hk
    (radialTileProofMapCode_faceCount_allWidth k hk)

end Undec.Core.Holant.Problem
