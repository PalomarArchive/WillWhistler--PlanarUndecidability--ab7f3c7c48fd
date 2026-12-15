module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathPairing
public import Mathlib.Tactic

/-!
# Numeric dart classifier for the red-only E5 writer

Every final output dart is either an old compact-join dart or one half
of exactly one appended block. The block index is a pair consisting of
a compact red-edge site and a subdivision step. The classifier depends
only on the writer's exact dart count and works for source loops and
parallel edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Numeric size of the final red-only E5 output. -/
theorem radialSourceE5Input_dartCount
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialSourceE5Input source k hk).val.dartCount =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (source.val.edgeCount * (2 * k * (k + 1)) *
          (pottsE5RedPathLength k source.val.edgeCount - 1)) := by
  unfold radialSourceE5Input
  rw [radialSourceJoinedRedSubdivision_dartCount]
  ring

/-- Each final dart is old or belongs to one named red-path block. -/
theorem radialE5OutputDart_cases
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount) :
    (∃ old : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
        dart.val = old.val) ∨
      (∃ redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))),
        ∃ step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1),
          dart = radialE5RedBlockRoot source k hk redSite step ∨
            dart = radialE5RedBlockLeaf source k hk redSite step) := by
  let compactDarts :=
    (radialSourceJoinedMap source.val source.property.1 k hk).dartCount
  let redCount := source.val.edgeCount * (2 * k * (k + 1))
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  by_cases hold : dart.val < compactDarts
  · left
    exact ⟨⟨dart.val, hold⟩, rfl⟩
  · right
    have hdart : dart.val < compactDarts + 2 * (redCount * extra) := by
      simpa only [compactDarts, redCount, extra,
        radialSourceE5Input_dartCount] using dart.isLt
    let index : Fin (redCount * extra) :=
      ⟨(dart.val - compactDarts) / 2, by omega⟩
    let redStep := finProdFinEquiv.symm index
    have hindex : index.val = redStep.2.val + extra * redStep.1.val := by
      have h := finProdFinEquiv.apply_symm_apply index
      have hv := congrArg Fin.val h
      change redStep.2.val + extra * redStep.1.val = index.val at hv
      exact hv.symm
    have hparity : (dart.val - compactDarts) % 2 < 2 :=
      Nat.mod_lt _ (by omega)
    by_cases heven : (dart.val - compactDarts) % 2 = 0
    · refine ⟨redStep.1, redStep.2, Or.inl ?_⟩
      apply Fin.ext
      rw [radialE5RedBlockRoot_val]
      have hcomm : extra * redStep.1.val =
          redStep.1.val * extra := Nat.mul_comm _ _
      dsimp only [index] at hindex
      change dart.val = compactDarts +
        2 * (redStep.1.val * extra + redStep.2.val)
      omega
    · refine ⟨redStep.1, redStep.2, Or.inr ?_⟩
      apply Fin.ext
      rw [radialE5RedBlockLeaf_val]
      have hcomm : extra * redStep.1.val =
          redStep.1.val * extra := Nat.mul_comm _ _
      dsimp only [index] at hindex
      change dart.val = compactDarts +
        2 * (redStep.1.val * extra + redStep.2.val) + 1
      omega

end Undec.Core.Holant.Problem
