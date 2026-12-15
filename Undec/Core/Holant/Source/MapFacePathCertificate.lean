module

public import Undec.Core.Holant.Source.MapFaceCycleIterate

/-!
# Finite explicit face paths

A path records one face-successor equation per dart. Its length then
gives a same-face witness without reducing one large iterate of a
nested rotation-system construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

theorem faceRotation_iterate_of_path
    (code : MapCode) (steps : ℕ)
    (path : Fin (steps + 1) → Fin code.dartCount)
    (hstep : ∀ index : Fin steps,
      code.faceRotation (path index.castSucc) = path index.succ) :
    (code.faceRotation^[steps]) (path ⟨0, by omega⟩) =
      path ⟨steps, by omega⟩ := by
  have hiter : ∀ count : ℕ, ∀ hcount : count ≤ steps,
      (code.faceRotation^[count]) (path ⟨0, by omega⟩) =
        path ⟨count, by omega⟩ := by
    intro count hcount
    induction count with
    | zero => rfl
    | succ count ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      convert hstep ⟨count, by omega⟩ using 1
      · congr 1
      · congr 1
  exact hiter steps le_rfl

/-- Both endpoints of a checked finite face path belong to one face. -/
theorem sameFace_of_facePath
    (code : MapCode) (hwell : code.WellFormed) (steps : ℕ)
    (path : Fin (steps + 1) → Fin code.dartCount)
    (hstep : ∀ index : Fin steps,
      code.faceRotation (path index.castSucc) = path index.succ)
    (first second : Fin code.dartCount)
    (hfirst : path ⟨0, by omega⟩ = first)
    (hlast : path ⟨steps, by omega⟩ = second) :
    (code.facePermutation hwell).SameCycle first second := by
  apply code.sameFace_of_faceRotation_iterate hwell steps
  rw [← hfirst, ← hlast]
  exact code.faceRotation_iterate_of_path steps path hstep

end MapCode

end Undec.Core.Holant.Source
