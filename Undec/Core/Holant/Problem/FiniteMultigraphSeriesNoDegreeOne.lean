module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank
public import Undec.Core.Holant.Problem.PlanarPottsRadialRedPathBarrier
public import Mathlib.Tactic

/-!
# Degree-one-free selections on a series path

At the internal vertex after path edge `i`, only edges `i` and `i+1`
are incident. A selected edge set without degree-one internal vertices
therefore selects either both or neither. This graph statement is
independent of a public map writer and applies to loops and parallel
original edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*}

/-- The edge entering internal path vertex `index`. -/
def seriesPathBefore (edge : E) {k : ℕ} (index : Fin k) :
    SeriesEdge E k :=
  (edge, ⟨index.val, by omega⟩)

/-- The edge leaving internal path vertex `index`. -/
def seriesPathAfter (edge : E) {k : ℕ} (index : Fin k) :
    SeriesEdge E k :=
  (edge, ⟨index.val + 1, by omega⟩)

/-- At an internal vertex of an abstract series stretch, exactly two
named edge occurrences are incident. -/
theorem seriesStretch_internal_incident_iff
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) (candidate : SeriesEdge E k) :
    (graph.seriesStretch k).source candidate =
        Sum.inr (edge, index) ∨
      (graph.seriesStretch k).target candidate =
        Sum.inr (edge, index) ↔
      candidate = seriesPathBefore edge index ∨
        candidate = seriesPathAfter edge index := by
  rcases candidate with ⟨other, position⟩
  constructor
  · intro h
    rcases h with hsource | htarget
    · have hpositive : position.val ≠ 0 := by
        intro hzero
        have hpzero : position = 0 := Fin.ext hzero
        simp [seriesStretch, hpzero] at hsource
      have hpair :
          ((other, ⟨position.val - 1, by omega⟩) : E × Fin k) =
            (edge, index) := by
        have hpositiveFin : position ≠ 0 := by
          intro heq
          exact hpositive (congrArg Fin.val heq)
        simpa [seriesStretch, hpositiveFin] using hsource
      have hedge : other = edge := congrArg Prod.fst hpair
      have hposition : position.val = index.val + 1 := by
        have hindex := congrArg (fun pair : E × Fin k => pair.2.val)
          hpair
        simp only at hindex
        omega
      right
      change (other, position) =
        (edge, (⟨index.val + 1, by omega⟩ : Fin (k + 1)))
      apply Prod.ext hedge
      exact Fin.ext hposition
    · have hnotLast : position.val ≠ k := by
        intro hlast
        simp [seriesStretch, hlast] at htarget
      have hpair :
          ((other, ⟨position.val, by omega⟩) : E × Fin k) =
            (edge, index) := by
        simpa [seriesStretch, hnotLast] using htarget
      left
      change (other, position) =
        (edge, (⟨index.val, by omega⟩ : Fin (k + 1)))
      have hedge : other = edge := congrArg Prod.fst hpair
      have hposition : position.val = index.val :=
        congrArg (fun pair : E × Fin k => pair.2.val) hpair
      exact Prod.ext hedge (Fin.ext hposition)
  · rintro (hbefore | hafter)
    · rw [hbefore]
      right
      simp [seriesStretch, seriesPathBefore, index.isLt.ne]
    · rw [hafter]
      left
      simp [seriesStretch, seriesPathAfter]

/-- A selected occurrence is the unique edge incident to a vertex. -/
def HasSelectedDegreeOneAt
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (vertex : V) : Prop :=
  ∃ chosen ∈ selected,
    (((graph.source chosen = vertex ∧ graph.target chosen ≠ vertex) ∨
      (graph.target chosen = vertex ∧ graph.source chosen ≠ vertex)) ∧
      ∀ other ∈ selected,
        graph.source other = vertex ∨ graph.target other = vertex →
          other = chosen)

private theorem seriesPathBefore_target
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    (graph.seriesStretch k).target (seriesPathBefore edge index) =
      Sum.inr (edge, index) := by
  simp [seriesStretch, seriesPathBefore, index.isLt.ne]

private theorem seriesPathBefore_source_ne
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    (graph.seriesStretch k).source (seriesPathBefore edge index) ≠
      Sum.inr (edge, index) := by
  simp only [seriesStretch, seriesPathBefore]
  split_ifs with hzero
  · simp
  · intro heq
    have hi :
        (⟨index.val - 1, by omega⟩ : Fin k) = index := by
      exact congrArg Prod.snd (Sum.inr.inj heq)
    have hval := congrArg Fin.val hi
    simp only at hval
    omega

private theorem seriesPathAfter_source
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    (graph.seriesStretch k).source (seriesPathAfter edge index) =
      Sum.inr (edge, index) := by
  simp [seriesStretch, seriesPathAfter]

private theorem seriesPathAfter_target_ne
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    (graph.seriesStretch k).target (seriesPathAfter edge index) ≠
      Sum.inr (edge, index) := by
  simp only [seriesStretch, seriesPathAfter]
  split_ifs with hlast
  · simp
  · intro heq
    have hi :
        (⟨index.val + 1, by omega⟩ : Fin k) = index := by
      exact congrArg Prod.snd (Sum.inr.inj heq)
    have hval := congrArg Fin.val hi
    simp only at hval
    omega

/-- An internal path vertex has degree one when exactly one of its
two incident series occurrences is selected. -/
theorem seriesStretch_internal_degreeOne_of_xor
    [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k))
    (edge : E) (index : Fin k)
    (hxor :
      (seriesPathBefore edge index ∈ selected ∧
          seriesPathAfter edge index ∉ selected) ∨
        (seriesPathBefore edge index ∉ selected ∧
          seriesPathAfter edge index ∈ selected)) :
    (graph.seriesStretch k).HasSelectedDegreeOneAt selected
      (Sum.inr (edge, index)) := by
  rcases hxor with ⟨hbefore, hafter⟩ | ⟨hbefore, hafter⟩
  · refine ⟨seriesPathBefore edge index, hbefore, ?_, ?_⟩
    · exact Or.inr
        ⟨seriesPathBefore_target graph k edge index,
          seriesPathBefore_source_ne graph k edge index⟩
    · intro other hselected hincident
      rcases (seriesStretch_internal_incident_iff
        graph k edge index other).mp hincident with h | h
      · exact h
      · exact False.elim (hafter (h ▸ hselected))
  · refine ⟨seriesPathAfter edge index, hafter, ?_, ?_⟩
    · exact Or.inl
        ⟨seriesPathAfter_source graph k edge index,
          seriesPathAfter_target_ne graph k edge index⟩
    · intro other hselected hincident
      rcases (seriesStretch_internal_incident_iff
        graph k edge index other).mp hincident with h | h
      · exact False.elim (hbefore (h ▸ hselected))
      · exact h

/-- Equal selection status on the two incident path occurrences
precludes selected degree one at their internal vertex. -/
theorem seriesStretch_internal_no_degreeOne_of_iff
    [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k))
    (edge : E) (index : Fin k)
    (hiff : seriesPathBefore edge index ∈ selected ↔
      seriesPathAfter edge index ∈ selected) :
    ¬ (graph.seriesStretch k).HasSelectedDegreeOneAt selected
      (Sum.inr (edge, index)) := by
  rintro ⟨chosen, hchosen, hends, hunique⟩
  have hincident :
      (graph.seriesStretch k).source chosen =
          Sum.inr (edge, index) ∨
        (graph.seriesStretch k).target chosen =
          Sum.inr (edge, index) :=
    hends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hnames := (seriesStretch_internal_incident_iff
    graph k edge index chosen).mp hincident
  have hbefore : seriesPathBefore edge index ∈ selected := by
    rcases hnames with h | h
    · rwa [h] at hchosen
    · exact hiff.mpr (by rwa [h] at hchosen)
  have hafter : seriesPathAfter edge index ∈ selected := hiff.mp hbefore
  have hbeforeInc := (seriesStretch_internal_incident_iff
    graph k edge index (seriesPathBefore edge index)).mpr (Or.inl rfl)
  have hafterInc := (seriesStretch_internal_incident_iff
    graph k edge index (seriesPathAfter edge index)).mpr (Or.inr rfl)
  have heq := (hunique _ hbefore hbeforeInc).trans
    (hunique _ hafter hafterInc).symm
  have hval := congrArg (fun pair : SeriesEdge E k => pair.2.val) heq
  change index.val = index.val + 1 at hval
  omega

/-- If no internal path vertex has degree one, each original edge's
entire replacement path is selected or entirely absent. -/
theorem seriesStretch_path_all_or_none_of_no_degreeOne
    [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k))
    (edge : E)
    (hno : ∀ index : Fin k,
      ¬ (graph.seriesStretch k).HasSelectedDegreeOneAt selected
        (Sum.inr (edge, index))) :
    (∀ position : Fin (k + 1), (edge, position) ∈ selected) ∨
      (∀ position : Fin (k + 1), (edge, position) ∉ selected) := by
  have hadjacent : ∀ index : Fin k,
      decide ((edge, (⟨index.val, by omega⟩ : Fin (k + 1))) ∈ selected) =
        decide ((edge, (⟨index.val + 1, by omega⟩ : Fin (k + 1))) ∈
          selected) := by
    intro index
    change decide (seriesPathBefore edge index ∈ selected) =
      decide (seriesPathAfter edge index ∈ selected)
    by_cases hbefore : seriesPathBefore edge index ∈ selected
    · by_cases hafter : seriesPathAfter edge index ∈ selected
      · simp [hbefore, hafter]
      · exact False.elim ((hno index)
          (seriesStretch_internal_degreeOne_of_xor graph k selected
            edge index (Or.inl ⟨hbefore, hafter⟩)))
    · by_cases hafter : seriesPathAfter edge index ∈ selected
      · exact False.elim ((hno index)
          (seriesStretch_internal_degreeOne_of_xor graph k selected
            edge index (Or.inr ⟨hbefore, hafter⟩)))
      · simp [hbefore, hafter]
  have hconstant := redPathSelection_constant k
    (fun position : Fin (k + 1) =>
      decide ((edge, position) ∈ selected)) hadjacent
  let first : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  by_cases hfirst : (edge, first) ∈ selected
  · left
    intro position
    have h := hconstant position
    change decide ((edge, position) ∈ selected) =
      decide ((edge, first) ∈ selected) at h
    have hbool : decide ((edge, position) ∈ selected) = true := by
      simpa [hfirst] using h
    exact of_decide_eq_true hbool
  · right
    intro position
    have h := hconstant position
    change decide ((edge, position) ∈ selected) =
      decide ((edge, first) ∈ selected) at h
    have hbool : decide ((edge, position) ∈ selected) = false := by
      simpa [hfirst] using h
    exact of_decide_eq_false hbool

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
