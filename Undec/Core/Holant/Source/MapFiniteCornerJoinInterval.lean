module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinCrossComponentPointwise

/-!
# Prefixes inside a finite corner-join interval

An interval is represented by dropping an initial list prefix and
taking a finite number of later sites. Folding an interval prefix
continues the original fold to the corresponding absolute index.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem joinFold_append
    {n : ℕ} (state : FixedDartMap n)
    (first second : List (Fin n × Fin n)) :
    state.joinFold (first ++ second) =
      (state.joinFold first).joinFold second := by
  exact List.foldl_append

theorem joinFold_intervalPrefix
    {n : ℕ} (state : FixedDartMap n)
    (sites : List (Fin n × Fin n))
    (start count index : ℕ) (hle : index ≤ count) :
    (state.joinFold (sites.take start)).joinFold
      (((sites.drop start).take count).take index) =
        state.joinFold (sites.take (start + index)) := by
  rw [List.take_take, min_eq_left hle]
  rw [List.take_add, state.joinFold_append]

theorem interval_getElem
    {n : ℕ} (sites : List (Fin n × Fin n))
    (start count index : ℕ)
    (hbound : index < ((sites.drop start).take count).length) :
    ((sites.drop start).take count)[index] =
      sites[start + index]'(by
        have hdrop : index < (sites.drop start).length := by
          have := hbound
          simp only [List.length_take] at this
          omega
        have hlen : (sites.drop start).length =
            sites.length - start := List.length_drop
        omega) := by
  rw [List.getElem_take]
  exact List.getElem_drop

end Undec.Core.Holant.Source.FixedDartMap
