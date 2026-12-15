module

public import Undec.Core.Holant.Problem.PlanarThreeColouringExclusiveCrossover
public import Undec.Core.Holant.Source.MapComponentReachability

/-!
# A three-pair face duplicator

Barbanchon, Figure 12, propagates a distinct reference-colour pair along
the boundary of one face. This file gives a compact concrete cell with
three ordered pair ports. It is the six-rim wheel: the six boundary
vertices surround one centre. All three boundary pairs consequently
carry the same ordered colours in every proper three-colouring.

The cell is an alternative local implementation of the pair-duplicator
relation, rather than the literal chain of exclusive-crossing diamonds
drawn in Figure 12. The map and its outer-face order are certified here;
putting copies into arbitrary faces requires a separate gluing theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement

/-- The outer six edges use darts `0` through `11`; the six spokes use
`12` through `23`. The even darts of the rim occur on the outer face in
their displayed order. -/
def facePairDuplicatorCode : MapCode where
  dartCount := 24
  rotation := ![12, 2, 14, 4, 16, 6, 18, 8, 20, 10, 22, 0,
    11, 15, 1, 17, 3, 19, 5, 21, 7, 23, 9, 13]
  pairing := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
    13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]

theorem facePairDuplicatorCode_wellFormed :
    facePairDuplicatorCode.WellFormed := by decide

set_option maxRecDepth 4096 in
theorem facePairDuplicatorCode_counts :
    facePairDuplicatorCode.vertexCount = 7 ∧
    facePairDuplicatorCode.edgeCount = 12 ∧
    facePairDuplicatorCode.faceCount = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private def pairWheelParent : Fin 24 → Fin 24 := ![
  0, 0, 1, 2, 3, 4, 5, 6, 9, 22, 11, 12,
  0, 12, 2, 13, 17, 15, 19, 17, 8, 19, 10, 22]

private def pairWheelRank : Fin 24 → ℕ := ![
  0, 1, 2, 3, 4, 5, 6, 7, 6, 5, 3, 2,
  1, 2, 3, 3, 5, 4, 6, 5, 7, 6, 4, 5]

private def pairWheelRotation : Fin 24 → Fin 24 :=
  facePairDuplicatorCode.rotation

private def pairWheelPairing : Fin 24 → Fin 24 :=
  facePairDuplicatorCode.pairing

private theorem pairWheelParent_step :
    ∀ dart : Fin 24, dart = 0 ∨
      pairWheelRotation (pairWheelParent dart) = dart ∨
      pairWheelPairing (pairWheelParent dart) = dart := by
  decide

private theorem pairWheelParent_rank :
    ∀ dart : Fin 24, dart = 0 ∨
      pairWheelRank (pairWheelParent dart) < pairWheelRank dart := by
  decide

private theorem pairWheelRoot_to_all (dart : Fin 24) :
    Relation.EqvGen facePairDuplicatorCode.ComponentStep
      (0 : Fin 24) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 24,
      pairWheelRank dart = rank →
        Relation.EqvGen facePairDuplicatorCode.ComponentStep
          (0 : Fin 24) dart from h (pairWheelRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := facePairDuplicatorCode.ComponentStep) (0 : Fin 24)
    · have hlt : pairWheelRank (pairWheelParent dart) < rank := by
        rw [← hrank]
        exact (pairWheelParent_rank dart).resolve_left hroot
      have hstep : facePairDuplicatorCode.ComponentStep
          (pairWheelParent dart) dart := by
        rcases pairWheelParent_step dart with hzero | hrotation | hpairing
        · exact (hroot hzero).elim
        · exact Or.inl hrotation
        · exact Or.inr hpairing
      exact Relation.EqvGen.trans (0 : Fin 24)
        (pairWheelParent dart) dart
        (ih (pairWheelRank (pairWheelParent dart)) hlt
          (pairWheelParent dart) rfl)
        (Relation.EqvGen.rel (pairWheelParent dart) dart hstep)

theorem facePairDuplicatorCode_connected :
    facePairDuplicatorCode.Connected := by
  intro start target
  apply (facePairDuplicatorCode.mem_reachableFrom_iff_eqvGen
    facePairDuplicatorCode_wellFormed start target).2
  exact Relation.EqvGen.trans start (0 : Fin 24) target
    (pairWheelRoot_to_all start).symm
    (pairWheelRoot_to_all target)

/-- The numbered wheel is a connected plane map with seven vertices,
twelve edges, and seven faces. -/
theorem facePairDuplicatorCode_isPlane : facePairDuplicatorCode.IsPlane := by
  obtain ⟨hv, he, hf⟩ := facePairDuplicatorCode_counts
  refine ⟨facePairDuplicatorCode_wellFormed, by decide,
    facePairDuplicatorCode_connected, ?_⟩
  change (facePairDuplicatorCode.vertexCount : ℤ) +
    facePairDuplicatorCode.faceCount - facePairDuplicatorCode.edgeCount = 2
  rw [hv, he, hf]
  norm_num

/-- Ordered boundary ports, grouped as three consecutive pairs
`(0,1)`, `(2,3)`, `(4,5)`. -/
def facePairDuplicatorPort : Fin 6 → Fin 24 := ![0, 2, 4, 6, 8, 10]

/-- Consecutive ports are consecutive darts of one actual face walk,
including the wrap from port five to port zero. -/
theorem facePairDuplicatorPort_faceOrder (port : Fin 6) :
    facePairDuplicatorCode.faceRotation (facePairDuplicatorPort port) =
      facePairDuplicatorPort (port + 1) := by
  fin_cases port <;> rfl

/-- The standalone cell is a valid official planar-colouring input. -/
def facePairDuplicatorInput : PlanarPottsInput :=
  ⟨facePairDuplicatorCode, facePairDuplicatorCode_isPlane⟩

/-- The public word is exactly the encoded 24-dart map, including both
finite tables. Its length is a fixed constant. -/
theorem facePairDuplicatorInput_publicWord :
    encodePlanarPottsInput facePairDuplicatorInput =
      encodePair encodeNat (encodeList encodeNat)
        (24, [12, 2, 14, 4, 16, 6, 18, 8, 20, 10, 22, 0,
          11, 15, 1, 17, 3, 19, 5, 21, 7, 23, 9, 13] ++
          [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
            13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]) := by
  rfl

set_option maxRecDepth 4096 in
/-- The fixed cell occupies 236 symbols in the public finite alphabet.
This is the complete encoding cost for the standalone cell; an ambient
substitution needs its own source-paid word compiler. -/
theorem facePairDuplicatorInput_publicWord_length :
    (encodePlanarPottsInput facePairDuplicatorInput).length = 236 := by
  decide

end Undec.Core.Holant.Problem
