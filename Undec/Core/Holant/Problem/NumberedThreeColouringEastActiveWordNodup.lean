module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord

/-!
# Distinctness of the active east-target words

East and west targets have independent tags, and complete columns
occupy disjoint column intervals. These finite-list facts discharge
the nodup premises of the abstract first-return update theorems.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord

def Target.column : Target → ℕ
  | .east _ column | .west _ column => column

theorem eastRun_nodup (n row column : ℕ) :
    (eastRun n row column).Nodup := by
  unfold eastRun
  apply List.Nodup.map
  · intro first second h
    cases h
    rfl
  · exact List.nodup_range'

theorem westRun_nodup (n row column : ℕ) :
    (westRun n row column).Nodup := by
  unfold westRun
  rw [List.nodup_reverse]
  apply List.Nodup.map
  · intro first second h
    cases h
    rfl
  · exact List.nodup_range'

theorem eastRun_mem_column
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ eastRun n row column) :
    target.column = column := by
  rcases List.mem_map.mp hmem with ⟨index, _, rfl⟩
  rfl

theorem westRun_mem_column
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ westRun n row column) :
    target.column = column := by
  have hforward : target ∈
      (List.range' row (n - row)).map (Target.west · column) := by
    simpa [westRun] using hmem
  rcases List.mem_map.mp hforward with ⟨index, _, rfl⟩
  rfl

theorem eastRun_westRun_disjoint
    (n firstRow secondRow column : ℕ) :
    (eastRun n firstRow column).Disjoint
      (westRun n secondRow column) := by
  intro target heast hwest
  rcases List.mem_map.mp heast with ⟨eastIndex, _, heq⟩
  have hforward : target ∈
      (List.range' secondRow (n - secondRow)).map
        (Target.west · column) := by
    simpa [westRun] using hwest
  rcases List.mem_map.mp hforward with ⟨westIndex, _, hwestEq⟩
  cases heq.trans hwestEq.symm

theorem fullColumn_nodup (n row column : ℕ) :
    (fullColumn n row column).Nodup := by
  exact List.Nodup.append
    (eastRun_nodup n row column)
    (westRun_nodup n row column)
    (eastRun_westRun_disjoint n row row column)

theorem fullColumn_mem_column
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ fullColumn n row column) :
    target.column = column := by
  rcases List.mem_append.mp hmem with heast | hwest
  · exact eastRun_mem_column n row column target heast
  · exact westRun_mem_column n row column target hwest

theorem descendingColumns_mem_bounds
    (n row low count : ℕ) (target : Target)
    (hmem : target ∈ descendingColumns n row low count) :
    low ≤ target.column ∧ target.column < low + count := by
  induction count with
  | zero => simp [descendingColumns] at hmem
  | succ count ih =>
      rcases List.mem_append.mp hmem with hhead | htail
      · have hcol := fullColumn_mem_column n row
          (low + count) target hhead
        constructor <;> omega
      · have hbound := ih htail
        constructor <;> omega

theorem descendingColumns_nodup
    (n row low count : ℕ) :
    (descendingColumns n row low count).Nodup := by
  induction count with
  | zero => simp [descendingColumns]
  | succ count ih =>
      change (fullColumn n row (low + count) ++
        descendingColumns n row low count).Nodup
      apply List.Nodup.append (fullColumn_nodup ..) ih
      intro target hhead htail
      have hcol := fullColumn_mem_column n row
        (low + count) target hhead
      have hbound := descendingColumns_mem_bounds n row low
        count target htail
      omega

theorem partialColumn_mem_column
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ partialColumn n row column) :
    target.column = column := by
  by_cases hzero : column = 0
  · subst column
    exact eastRun_mem_column n row 0 target
      (by simpa [partialColumn] using hmem)
  · simp only [partialColumn, hzero, ↓reduceIte] at hmem
    rcases List.mem_append.mp hmem with heast | hwest
    · exact eastRun_mem_column n row column target heast
    · exact westRun_mem_column n (row + 1) column target hwest

theorem partialColumn_nodup
    (n row column : ℕ) :
    (partialColumn n row column).Nodup := by
  by_cases hzero : column = 0
  · subst column
    simpa [partialColumn] using eastRun_nodup n row 0
  · simp only [partialColumn, hzero, ↓reduceIte]
    exact List.Nodup.append
      (eastRun_nodup n row column)
      (westRun_nodup n (row + 1) column)
      (eastRun_westRun_disjoint n row (row + 1) column)

theorem lowerTail_mem_column_lt
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ lowerTail n row column) :
    target.column < column := by
  by_cases hzero : column = 0
  · simp [lowerTail, hzero] at hmem
  · have hpositive : 0 < column := Nat.pos_of_ne_zero hzero
    simp only [lowerTail, hzero, ↓reduceIte] at hmem
    rcases List.mem_append.mp hmem with hdesc | heast
    · have hbound := descendingColumns_mem_bounds n (row + 1)
        1 (column - 1) target hdesc
      omega
    · have hcol := eastRun_mem_column n (row + 1) 0 target heast
      omega

theorem lowerTail_nodup
    (n row column : ℕ) :
    (lowerTail n row column).Nodup := by
  by_cases hzero : column = 0
  · simp [lowerTail, hzero]
  · simp only [lowerTail, hzero, ↓reduceIte]
    apply List.Nodup.append
      (descendingColumns_nodup ..)
      (eastRun_nodup ..)
    intro target hdesc heast
    have hbound := descendingColumns_mem_bounds n (row + 1)
      1 (column - 1) target hdesc
    have hcol := eastRun_mem_column n (row + 1) 0 target heast
    omega

theorem higherTail_mem_column_gt
    (n row column : ℕ) (target : Target)
    (hmem : target ∈ higherTail n row column) :
    column < target.column := by
  have hbound := descendingColumns_mem_bounds n row (column + 1)
    (row - column - 2) target hmem
  omega

theorem higherTail_nodup
    (n row column : ℕ) :
    (higherTail n row column).Nodup :=
  descendingColumns_nodup ..

/-- All active target labels in every row-major east state are
distinct, with no width or gap premise. -/
theorem activeWord_nodup (n row column : ℕ) :
    (activeWord n row column).Nodup := by
  unfold activeWord
  have hfirst : (partialColumn n row column ++
      lowerTail n row column).Nodup := by
    apply List.Nodup.append
      (partialColumn_nodup ..) (lowerTail_nodup ..)
    intro target hpartial hlower
    have hcol := partialColumn_mem_column n row column
      target hpartial
    have hlt := lowerTail_mem_column_lt n row column
      target hlower
    omega
  apply List.Nodup.append hfirst (higherTail_nodup ..)
  intro target hleft hright
  rcases List.mem_append.mp hleft with hpartial | hlower
  · have hcol := partialColumn_mem_column n row column
      target hpartial
    have hgt := higherTail_mem_column_gt n row column
      target hright
    omega
  · have hlt := lowerTail_mem_column_lt n row column
      target hlower
    have hgt := higherTail_mem_column_gt n row column
      target hright
    omega

theorem newColumnWord_nodup (n row : ℕ) :
    (newColumnWord n row).Nodup := by
  unfold newColumnWord
  exact List.Nodup.append
    (eastRun_nodup ..)
    (westRun_nodup ..)
    (eastRun_westRun_disjoint ..)

/-- At a row-ending request the current active word and the fresh
column word use disjoint target columns. -/
theorem lastGap_combined_nodup
    (n row column : ℕ)
    (hrow : row < n) (hlast : column + 2 = row) :
    (Target.east row column ::
      (descendingColumns n (row + 1) 1 column ++
        eastRun n (row + 1) 0) ++
        (Target.west row (column + 1) ::
          fullColumn n (row + 1) (column + 1))).Nodup := by
  let oldTail := descendingColumns n (row + 1) 1 column ++
    eastRun n (row + 1) 0
  let freshTail := fullColumn n (row + 1) (column + 1)
  have hwords := activeWord_lastGap_merge n row column hrow hlast
  have holdNodup : (Target.east row column :: oldTail).Nodup := by
    rw [← show activeWord n row column =
        Target.east row column :: oldTail from by
          simpa [oldTail] using hwords.1]
    exact activeWord_nodup n row column
  have hfreshNodup :
      (Target.west row (column + 1) :: freshTail).Nodup := by
    have hnew := newColumnWord_nodup n row
    rw [hwords.2.1] at hnew
    simpa [freshTail] using (List.nodup_append_comm).mp hnew
  have hcombined :
      ((Target.east row column :: oldTail) ++
        (Target.west row (column + 1) :: freshTail)).Nodup := by
    apply List.Nodup.append holdNodup hfreshNodup
    intro target hold hfresh
    have hleft : target.column ≤ column := by
      rcases List.mem_cons.mp hold with heq | htail
      · subst target
        exact le_rfl
      · rcases List.mem_append.mp htail with hdesc | heast
        · have hbound := descendingColumns_mem_bounds n
            (row + 1) 1 column target hdesc
          omega
        · have hcol := eastRun_mem_column n (row + 1) 0
            target heast
          omega
    have hright : target.column = column + 1 := by
      rcases List.mem_cons.mp hfresh with heq | htail
      · subst target
        rfl
      · exact fullColumn_mem_column n (row + 1)
          (column + 1) target htail
    omega
  simpa [oldTail, freshTail, List.append_assoc] using hcombined

end Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord
