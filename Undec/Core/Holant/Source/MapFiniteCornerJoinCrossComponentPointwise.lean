module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinCrossComponentFace

/-!
# Pointwise certificate for a finite cross-component join schedule

The recursive schedule resource can be checked against the public
list index: at each index, evaluate the physical prefix and verify
that the next two rotation successors are in different components.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem crossComponentJoinSchedule_of_pointwise
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hpoint : ∀ i : Fin sites.length,
      let current := state.joinFold (sites.take i.val)
      let site := sites[i.val]
      ¬(current.val.componentPermutationSystem
        (state.joinFold_wellFormed hwell (sites.take i.val))).Connected
          (current.val.rotation
            (Fin.cast current.property.symm site.1))
          (current.val.rotation
            (Fin.cast current.property.symm site.2))) :
    state.CrossComponentJoinSchedule hwell sites := by
  induction sites generalizing state with
  | nil => trivial
  | cons site rest ih =>
      have hhead := hpoint ⟨0, by simp⟩
      have hfirst :
          ¬(state.val.componentPermutationSystem hwell).Connected
            (state.val.rotation
              (Fin.cast state.property.symm site.1))
            (state.val.rotation
              (Fin.cast state.property.symm site.2)) := by
        simpa only [List.take_zero, FixedDartMap.joinFold,
          List.foldl_nil, List.getElem_cons_zero] using hhead
      refine ⟨hfirst, ih (state.join site)
        (state.join_wellFormed hwell site) ?_⟩
      intro i
      have hj := hpoint ⟨i.val + 1, by simp⟩
      simpa only [List.take_succ_cons, List.getElem_cons_succ,
        FixedDartMap.joinFold, List.foldl_cons] using hj

end Undec.Core.Holant.Source.FixedDartMap
