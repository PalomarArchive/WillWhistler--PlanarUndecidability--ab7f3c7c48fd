module

public import Undec.Core.Holant.Problem.FiniteMultigraphPathSegments

/-!
# Missing-edge cuts on a finite path

The classifier for a path position asks whether any missing edge lies
before or after that cut. Moving a cut across a selected edge leaves
both answers unchanged and leaves the set of right candidates
unchanged. These facts isolate the selected-edge compatibility part
of the general indexed-gap quotient.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {n : ℕ}

def hasMissingBefore (missing : Finset (Fin n)) (cut : ℕ) : Prop :=
  ∃ index ∈ missing, index.val < cut

def hasMissingAfter (missing : Finset (Fin n)) (cut : ℕ) : Prop :=
  ∃ index ∈ missing, cut ≤ index.val

noncomputable def rightMissingCandidates
    (missing : Finset (Fin n)) (cut : ℕ) : Finset (Fin n) := by
  classical
  exact missing.filter fun index => cut ≤ index.val

theorem mem_rightMissingCandidates_iff
    (missing : Finset (Fin n)) (cut : ℕ) (index : Fin n) :
    index ∈ rightMissingCandidates missing cut ↔
      index ∈ missing ∧ cut ≤ index.val := by
  classical
  simp [rightMissingCandidates]

theorem rightMissingCandidates_nonempty_iff
    (missing : Finset (Fin n)) (cut : ℕ) :
    (rightMissingCandidates missing cut).Nonempty ↔
      hasMissingAfter missing cut := by
  simp only [Finset.nonempty_def, mem_rightMissingCandidates_iff,
    hasMissingAfter]

private theorem missing_at_cut_false
    (missing : Finset (Fin n)) (index : Fin n)
    (hSelected : index ∉ missing) (other : Fin n)
    (hOther : other ∈ missing) (hVal : other.val = index.val) : False := by
  have hEq : other = index := Fin.ext hVal
  exact hSelected (hEq ▸ hOther)

theorem hasMissingBefore_succ_iff
    (missing : Finset (Fin n)) (index : Fin n)
    (hSelected : index ∉ missing) :
    hasMissingBefore missing index.val ↔
      hasMissingBefore missing (index.val + 1) := by
  constructor
  · rintro ⟨other, hOther, hLt⟩
    exact ⟨other, hOther, by omega⟩
  · rintro ⟨other, hOther, hLt⟩
    by_cases hStrict : other.val < index.val
    · exact ⟨other, hOther, hStrict⟩
    · have hEqVal : other.val = index.val := by omega
      exact False.elim
        (missing_at_cut_false missing index hSelected other hOther hEqVal)

theorem hasMissingAfter_succ_iff
    (missing : Finset (Fin n)) (index : Fin n)
    (hSelected : index ∉ missing) :
    hasMissingAfter missing index.val ↔
      hasMissingAfter missing (index.val + 1) := by
  constructor
  · rintro ⟨other, hOther, hGe⟩
    by_cases hStrict : index.val + 1 ≤ other.val
    · exact ⟨other, hOther, hStrict⟩
    · have hEqVal : other.val = index.val := by omega
      exact False.elim
        (missing_at_cut_false missing index hSelected other hOther hEqVal)
  · rintro ⟨other, hOther, hGe⟩
    exact ⟨other, hOther, by omega⟩

theorem rightMissingCandidates_succ_eq
    (missing : Finset (Fin n)) (index : Fin n)
    (hSelected : index ∉ missing) :
    rightMissingCandidates missing index.val =
      rightMissingCandidates missing (index.val + 1) := by
  ext other
  simp only [mem_rightMissingCandidates_iff]
  constructor
  · rintro ⟨hOther, hGe⟩
    by_cases hStrict : index.val + 1 ≤ other.val
    · exact ⟨hOther, hStrict⟩
    · have hEqVal : other.val = index.val := by omega
      exact False.elim
        (missing_at_cut_false missing index hSelected other hOther hEqVal)
  · rintro ⟨hOther, hGe⟩
    exact ⟨hOther, by omega⟩

/-- Least missing path edge at or after a cut, when one exists. -/
noncomputable def rightMissing (missing : Finset (Fin n))
    (cut : ℕ) (hAfter : hasMissingAfter missing cut) : Fin n :=
  (rightMissingCandidates missing cut).min'
    ((rightMissingCandidates_nonempty_iff missing cut).mpr hAfter)

theorem rightMissing_mem_candidates
    (missing : Finset (Fin n)) (cut : ℕ)
    (hAfter : hasMissingAfter missing cut) :
    rightMissing missing cut hAfter ∈
      rightMissingCandidates missing cut :=
  Finset.min'_mem _ _

theorem rightMissing_mem_nonFirstMissing
    (missing : Finset (Fin n)) (cut : ℕ)
    (hBefore : hasMissingBefore missing cut)
    (hAfter : hasMissingAfter missing cut) :
    rightMissing missing cut hAfter ∈
      nonFirstMissing missing := by
  have hRight := (mem_rightMissingCandidates_iff missing cut _).mp
    (rightMissing_mem_candidates missing cut hAfter)
  obtain ⟨left, hLeft, hLt⟩ := hBefore
  apply (mem_nonFirstMissing_iff missing _).mpr
  exact ⟨hRight.1, left, hLeft, by omega⟩

/-- No missing position lies between the cut and its least missing
position on the right. -/
theorem selected_before_rightMissing
    (missing : Finset (Fin n)) (cut : ℕ)
    (hAfter : hasMissingAfter missing cut)
    (index : Fin n) (hLower : cut ≤ index.val)
    (hUpper : index.val < (rightMissing missing cut hAfter).val) :
    index ∉ missing := by
  intro hMissing
  have hCandidate : index ∈ rightMissingCandidates missing cut :=
    (mem_rightMissingCandidates_iff missing cut index).mpr
      ⟨hMissing, hLower⟩
  have hMin := (rightMissingCandidates missing cut).min'_le
    index hCandidate
  exact (not_lt_of_ge hMin) hUpper

/-- Cut classification before graph-specific quotient classes are
inserted. A detached run is labeled by its right missing edge. -/
noncomputable def classifyCut {Q : Type*}
    (missing : Finset (Fin n)) (source target : Q) (cut : ℕ) :
    Q ⊕ ↥(nonFirstMissing missing) := by
  classical
  exact if hBefore : hasMissingBefore missing cut then
    if hAfter : hasMissingAfter missing cut then
      Sum.inr ⟨rightMissing missing cut hAfter,
        rightMissing_mem_nonFirstMissing missing cut hBefore hAfter⟩
    else Sum.inl target
  else Sum.inl source

/-- Moving a cut across a present edge leaves its classification
unchanged. -/
theorem classifyCut_succ_eq {Q : Type*}
    (missing : Finset (Fin n)) (source target : Q)
    (index : Fin n) (hSelected : index ∉ missing) :
    classifyCut missing source target index.val =
      classifyCut missing source target (index.val + 1) := by
  have hBeforeIff := hasMissingBefore_succ_iff missing index hSelected
  have hAfterIff := hasMissingAfter_succ_iff missing index hSelected
  by_cases hBefore : hasMissingBefore missing index.val
  · have hBefore' := hBeforeIff.mp hBefore
    by_cases hAfter : hasMissingAfter missing index.val
    · have hAfter' := hAfterIff.mp hAfter
      have hCandidates :=
        rightMissingCandidates_succ_eq missing index hSelected
      simp [classifyCut, hBefore, hBefore', hAfter, hAfter',
        rightMissing, hCandidates]
    · have hAfter' : ¬hasMissingAfter missing (index.val + 1) :=
        fun h => hAfter (hAfterIff.mpr h)
      simp [classifyCut, hBefore, hBefore', hAfter, hAfter']
  · have hBefore' : ¬hasMissingBefore missing (index.val + 1) :=
      fun h => hBefore (hBeforeIff.mpr h)
    simp [classifyCut, hBefore, hBefore']

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
