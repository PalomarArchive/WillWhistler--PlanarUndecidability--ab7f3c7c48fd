module

public import Undec.SingleConstraint.GadgetContents
public import Undec.Core.Holant.Diagram.OrderedGadgetAdjacentPairPlanarity

/-! Contraction of the adjacent first and last boundary positions. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.HalfEdge
open Undec.Core.Holant.Diagram.OrderedGadget
open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Encoding.IndexRemoval

private theorem last_ne_zero (w : ℕ) : (Fin.last (w + 1) : Fin (w + 2)) ≠ 0 := by
  intro h
  have eq := congrArg Fin.val h
  simp at eq

/-- Close a pair across the end of the cyclic boundary list. -/
def closeExteriorPair {q w : ℕ} (G : OrderedGadget Qbar q (w + 2)) : OrderedGadget Qbar q w :=
  (G.closePair (Fin.last (w + 1)) 0 (ne_of_gt Fin.last_pos)).castPortCount (by omega)

theorem closeExteriorPair_planar {q w : ℕ} (G : OrderedGadget Qbar q (w + 2))
    (plane : G.IsComponentwiseOuterPlane) (width : 0 < w) :
    (closeExteriorPair G).IsComponentwiseOuterPlane := by
  unfold closeExteriorPair
  apply castPortCount_isComponentwiseOuterPlane
  let predecessor : Fin (w + 2) := ⟨w, by omega⟩
  have hnotLast : predecessor ≠ Fin.last (w + 1) := by
    intro he
    have hv := congrArg Fin.val he
    change w = w + 1 at hv
    omega
  have hnotZero : predecessor ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change w = 0 at hv
    omega
  have previousLast : (finRotate (w + 2)).symm (Fin.last (w + 1)) = predecessor := by
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero (last_ne_zero w)]
    simp [predecessor]
  have previousZero : (finRotate (w + 2)).symm 0 = Fin.last (w + 1) := by
    apply (finRotate (w + 2)).injective
    simp
  exact G.closePair_adjacent_isComponentwiseOuterPlane _ _ predecessor (last_ne_zero w) hnotLast hnotZero
    previousLast previousZero plane

/-- Closing the two exterior ends also preserves planarity when they are
the only boundary positions. -/
theorem closeExteriorPair_planar_all {q w : ℕ} (G : OrderedGadget Qbar q (w + 2))
    (plane : G.IsComponentwiseOuterPlane) : (closeExteriorPair G).IsComponentwiseOuterPlane := by
  by_cases pos : 0 < w
  · exact closeExteriorPair_planar G plane pos
  have zero : w = 0 := Nat.eq_zero_of_not_pos pos
  subst w
  unfold closeExteriorPair
  apply castPortCount_isComponentwiseOuterPlane
  have port (i : Fin 2) : G.codePort i = i.cast G.boundaryCount_eq.symm := by
    apply Fin.ext
    have h := G.boundaryEquiv_val (G.codePort i)
    have hinv : G.boundaryEquiv (G.codePort i) = i := G.boundaryEquiv.apply_symm_apply i
    rw [hinv] at h
    exact h.symm
  obtain ⟨different, forward, backward⟩ :=
    Undec.Core.Holant.Source.ShapeCode.boundaryTwo_isDisplayedTwoCycle G.shape G.wellFormed G.boundaryCount_eq
  rw [← port 0, ← port 1] at different forward backward
  exact Undec.Core.Holant.Source.ShapeCode.gluePair_isPlanar_of_twoCycle
    G.shape G.wellFormed (G.codePort 1) (G.codePort 0) (G.codePort_ne (by decide))
    ⟨different.symm, backward, forward⟩ plane

/-- The geometry of closing the cyclic exterior pair is determined by the shape. -/
theorem closeExteriorPair_shape_congr {q w : ℕ} {G G' : OrderedGadget Qbar q (w + 2)}
    (same : G.shape = G'.shape) : (closeExteriorPair G).shape = (closeExteriorPair G').shape := by
  simp only [closeExteriorPair, castPortCount_shape]
  exact closePair_shape_congr same _ _ _

theorem closeExteriorPair_contents {q w : ℕ} (G : OrderedGadget Qbar q (w + 2)) :
    vertexContents (closeExteriorPair G) = vertexContents G := by
  rw [closeExteriorPair, vertexContents_cast]
  rfl

/-- Boundary assignment with the same auxiliary value at either end. -/
def exteriorAssignment {q w : ℕ} (states : Fin w → Fin q) (aux : Fin q) : Fin (w + 2) → Fin q :=
  Fin.cons aux (Fin.snoc states aux)

theorem closeExteriorPair_evaluate {q w : ℕ} (G : OrderedGadget Qbar q (w + 2)) (x : Fin w → Fin q) :
    (closeExteriorPair G).evaluate x = ∑ a : Fin q, G.evaluate (exteriorAssignment x a) := by
  rw [closeExteriorPair, evaluate_castPortCount, evaluate_closePair]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro aux _
  apply congrArg G.evaluate
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [extendBoundaryAssignment_first, exteriorAssignment]
    change aux = Fin.snoc (α := fun _ => Fin q) x aux (Fin.last w)
    rw [Fin.snoc_last]
  · refine Fin.cases ?_ (fun t => ?_) j
    · simp [exteriorAssignment]
    · let old := (Fin.succ t).castSucc
      have oldLast : old ≠ Fin.last (w + 1) := by
        intro eq
        have v := congrArg Fin.val eq
        change t.val + 1 = w + 1 at v
        omega
      have oldZero : old ≠ 0 := by
        intro eq
        have v := congrArg Fin.val eq
        change t.val + 1 = 0 at v
        omega
      let survivor : {k : Fin (w + 2) // k ≠ Fin.last (w + 1) ∧ k ≠ 0} := ⟨old, oldLast, oldZero⟩
      have number : Fin.cast (show w + 2 - 2 = w by omega)
          (removeTwoEquivOfDistinct (Fin.last (w + 1)) 0 (last_ne_zero w) survivor) = t := by
        apply Fin.ext
        rw [Fin.val_cast, removeTwoEquivOfDistinct_val]
        unfold compressTwo removedBelow
        change t.val + 1 - ((if w + 1 < t.val + 1 then 1 else 0) + if 0 < t.val + 1 then 1 else 0) = t.val
        simp [show ¬w + 1 < t.val + 1 by omega]
      rw [extendBoundaryAssignment_surviving _ _ _ _ survivor]
      change x (Fin.cast (show w + 2 - 2 = w by omega)
        (removeTwoEquivOfDistinct (Fin.last (w + 1)) 0 (last_ne_zero w) survivor)) =
        Fin.snoc (α := fun _ => Fin q) x aux t.castSucc
      rw [number, Fin.snoc_castSucc]

end Undec.SingleConstraint
