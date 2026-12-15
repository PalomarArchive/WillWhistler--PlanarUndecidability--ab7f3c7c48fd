module

public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphComponentParity

/-!
# Perfect matching parity on each graph component

Selected edge flags can be counted either at their incident vertices or
as the two endpoints of their labelled edges. This identifies the
mod-two edge-incidence vector with the selected-flag count, even for
loops and parallel edge labels. A one-hot selected-flag condition then
makes every connected component have an even number of vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Vertex at one of the two flags of a labelled edge. -/
def endpointFlagVertex (source target : E → V) (flag : E × Fin 2) : V :=
  if flag.2 = 0 then source flag.1 else target flag.1

omit [Fintype V] in
/-- The incidence parity at one vertex is the cardinality modulo two
of the selected incident flags. -/
theorem edgeParityMap_eq_selectedFlags_card
    (source target : E → V) (selected : E → Prop) (vertex : V) :
    edgeParityMap source target
      (fun row => if selected row then 1 else 0) vertex =
      (Fintype.card {flag : E × Fin 2 //
        endpointFlagVertex source target flag = vertex ∧
          selected flag.1} : ZMod 2) := by
  change (∑ row : E, endpointIncidence source target vertex row *
    (if selected row then (1 : ZMod 2) else 0)) = _
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp only [endpointFlagVertex, endpointIncidence, Fin.isValue]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hs : selected row <;> by_cases hsource : source row = vertex <;>
    by_cases htarget : target row = vertex <;> simp [hs, hsource, htarget]

omit [Fintype V] in
/-- Exactly one selected flag at every vertex gives the mod-two
perfect-matching incidence equation. -/
theorem edgeParityMap_eq_one_of_oneHotFlags
    (source target : E → V) (selected : E → Prop)
    (hone : ∀ vertex : V,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex source target flag = vertex ∧
          selected flag.1},
        ∀ other, other = flag) :
    edgeParityMap source target
      (fun row => if selected row then 1 else 0) = fun _ => 1 := by
  funext vertex
  rw [edgeParityMap_eq_selectedFlags_card,
    Fintype.card_eq_one_iff.mpr (hone vertex)]
  rfl

/-- Every component of a finite multigraph with an exact-one
selected-flag assignment has even vertex count. -/
theorem even_card_endpointComponent_of_oneHotFlags
    (source target : E → V) (selected : E → Prop)
    (hone : ∀ vertex : V,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex source target flag = vertex ∧
          selected flag.1},
        ∀ other, other = flag)
    (component : EndpointComponent source target) :
    Even (Finset.univ.filter (fun vertex =>
      endpointComponent source target vertex = component)).card := by
  exact even_card_endpointComponent_of_perfectToggle
    source target (fun row => if selected row then 1 else 0)
      (edgeParityMap_eq_one_of_oneHotFlags source target selected hone)
      component

end
end Undec.Core.Holant.Algorithm.Pfaffian
