module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClause

/-!
# Transport the one-in-three clause through a colour frame

The local clause table uses colours `0,1,2` for false, reference and
true. Every proper anchor triangle supplies an arbitrary permutation
of these three colours. This file keeps the full frame as an explicit
resource and proves that transport changes neither the clause relation
nor its private-colouring multiplicity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Relabelling all colours by a permutation preserves and reflects
proper colouring of any numbered map. -/
theorem properThreeColouring_perm_iff
    (code : MapCode) (frame : Equiv.Perm (Fin 3))
    (colour : Fin code.dartCount → Fin 3) :
    ProperThreeColouring code (fun dart => frame (colour dart)) ↔
      ProperThreeColouring code colour := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · intro dart
      exact frame.injective (hrotation dart)
    · intro dart heq
      exact hpairing dart (congrArg frame heq)
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · intro dart
      exact congrArg frame (hrotation dart)
    · intro dart heq
      exact hpairing dart (frame.injective heq)

/-- The frame-coloured clause keeps the original factor-one relation
for every choice of the three named global colours. -/
theorem oneInThreeClause_frame_proper_iff
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3) :
    ProperThreeColouring oneInThreeClauseCode
      (fun dart => frame
        (oneInThreeClauseColour bits privateColour
          (oneInThreeClauseVertex dart))) ↔
      OneInThree (bits 0) (bits 1) (bits 2) ∧
        privateColour = oneInThreeClausePrivate bits := by
  rw [properThreeColouring_perm_iff]
  exact oneInThreeClause_proper_iff bits privateColour

/-- With one supplied frame, each satisfying Boolean triple has one
private-colour extension, independently of the names of the colours. -/
theorem oneInThreeClause_frame_private_count
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    Fintype.card
        {privateColour : Fin 5 → Fin 3 //
          ProperThreeColouring oneInThreeClauseCode
            (fun dart => frame
              (oneInThreeClauseColour bits privateColour
                (oneInThreeClauseVertex dart)))} =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  simp_rw [oneInThreeClause_frame_proper_iff]
  by_cases h : OneInThree (bits 0) (bits 1) (bits 2)
  · simp only [h, true_and, ite_eq_left]
    apply Finset.card_eq_one.mpr
    refine ⟨oneInThreeClausePrivate bits, ?_⟩
    ext privateColour
    simp
  · simp only [h, false_and]
    simp

end Undec.Core.Holant.Problem
