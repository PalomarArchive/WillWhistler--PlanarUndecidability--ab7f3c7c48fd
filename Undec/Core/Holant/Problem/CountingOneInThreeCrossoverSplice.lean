module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverAdjoin

/-!
# Splicing the counted crossover into two literal occurrences

A site identifies one row and one of its three ordered occurrences.
The two sites may be in the same clause, or may refer to repeated
variables. The fixed crossover copies the selected old variables to
fresh ports `2,3`; these fresh ports replace the selected occurrences.
The resulting formula has exactly the old number of models. Geometry
of an embedded crossing and physical production of the output word
are separate obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace PositiveOneInThreeCNF

/-- A literal occurrence has a clause index and a slot index. -/
abbrev OccurrenceSite (formula : PositiveOneInThreeCNF) :=
  Fin formula.clauses.length × Fin 3

/-- The variable occupying one of the three clause slots. -/
def clauseEntry {n : ℕ} (clause : Fin n × Fin n × Fin n)
    (slot : Fin 3) : Fin n :=
  ![clause.1, clause.2.1, clause.2.2] slot

/-- The original variable at a numbered occurrence site. -/
def occurrenceVariable (formula : PositiveOneInThreeCNF)
    (site : formula.OccurrenceSite) : Fin formula.varCount :=
  clauseEntry (formula.clauses.get site.1) site.2

/-- Original or substituted variable at one occurrence. If both
sites coincide, the first crossing port has precedence. -/
def crossoverSpliceEntry (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (row : Fin formula.clauses.length) (slot : Fin 3) :
    Fin (formula.varCount + 15) :=
  if (row, slot) = first then Fin.natAdd formula.varCount (0 : Fin 15)
  else if (row, slot) = second then
    Fin.natAdd formula.varCount (1 : Fin 15)
  else Fin.castAdd 15 (clauseEntry (formula.clauses.get row) slot)

/-- Each old clause is rebuilt at the same row index and in the same
three occurrence slots, with the two selected slots replaced. -/
def crossoverSpliceClauses (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    List (Fin (formula.varCount + 15) × Fin (formula.varCount + 15) ×
      Fin (formula.varCount + 15)) :=
  List.ofFn (fun row : Fin formula.clauses.length =>
    (crossoverSpliceEntry formula first second row 0,
     crossoverSpliceEntry formula first second row 1,
     crossoverSpliceEntry formula first second row 2))

/-- Replace two selected occurrences by the copied output ports of
the fixed planar crossover and append its twelve clauses. -/
def spliceCrossover (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    PositiveOneInThreeCNF where
  varCount := formula.varCount + 15
  clauses := formula.crossoverSpliceClauses first second ++
    crossoverClauses (formula.occurrenceVariable first)
      (formula.occurrenceVariable second)

/-- A satisfying fixed crossover identifies each output port with
its corresponding input variable in the enlarged formula. -/
theorem crossover_port_bits
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount)
    (bits : Fin (formula.varCount + 15) → Bool)
    (h : oneInThreeCrossoverFormula.Satisfies
      (bits ∘ crossoverVariableMap x y)) :
    bits (Fin.natAdd formula.varCount (0 : Fin 15)) =
        bits (Fin.castAdd 15 x) ∧
      bits (Fin.natAdd formula.varCount (1 : Fin 15)) =
        bits (Fin.castAdd 15 y) := by
  have hvalid := (oneInThreeCrossoverFormula_satisfies_iff _).1 h
  have hports := oneInThreeCrossover_ports _ hvalid
  constructor
  · have hp : bits (crossoverVariableMap x y (2 : Fin 17)) =
        bits (crossoverVariableMap x y (0 : Fin 17)) := hports.1
    simpa [crossoverVariableMap] using hp
  · have hp : bits (crossoverVariableMap x y (3 : Fin 17)) =
        bits (crossoverVariableMap x y (1 : Fin 17)) := hports.2.1
    simpa [crossoverVariableMap] using hp

/-- Once the crossover clauses hold, each replaced literal has exactly
the value of the original occurrence. -/
theorem crossoverSpliceEntry_eval
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (bits : Fin (formula.varCount + 15) → Bool)
    (h : oneInThreeCrossoverFormula.Satisfies
      (bits ∘ crossoverVariableMap
        (formula.occurrenceVariable first)
        (formula.occurrenceVariable second)))
    (row : Fin formula.clauses.length) (slot : Fin 3) :
    bits (crossoverSpliceEntry formula first second row slot) =
      bits (Fin.castAdd 15
        (clauseEntry (formula.clauses.get row) slot)) := by
  obtain ⟨hfirstPort, hsecondPort⟩ :=
    crossover_port_bits formula
      (formula.occurrenceVariable first)
      (formula.occurrenceVariable second) bits h
  unfold crossoverSpliceEntry
  split_ifs with hfirst hsecond
  · cases hfirst
    simpa [occurrenceVariable] using hfirstPort
  · cases hsecond
    simpa [occurrenceVariable] using hsecondPort
  · rfl

/-- The old clause table and the spliced clause table have identical
truth values whenever the fixed crossover clauses are satisfied. -/
theorem crossoverSpliceClauses_satisfies_iff
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (bits : Fin (formula.varCount + 15) → Bool)
    (h : oneInThreeCrossoverFormula.Satisfies
      (bits ∘ crossoverVariableMap
        (formula.occurrenceVariable first)
        (formula.occurrenceVariable second))) :
    (∀ clause ∈ formula.crossoverSpliceClauses first second,
      OneInThree (bits clause.1) (bits clause.2.1)
        (bits clause.2.2)) ↔
      formula.Satisfies (bits ∘ Fin.castAdd 15) := by
  unfold crossoverSpliceClauses
  rw [List.forall_mem_ofFn_iff]
  unfold Satisfies
  rw [List.forall_mem_iff_get]
  change (∀ row : Fin formula.clauses.length,
      OneInThree
        (bits (crossoverSpliceEntry formula first second row 0))
        (bits (crossoverSpliceEntry formula first second row 1))
        (bits (crossoverSpliceEntry formula first second row 2))) ↔
    (∀ row : Fin formula.clauses.length,
      OneInThree
        (bits (Fin.castAdd 15 (formula.clauses.get row).1))
        (bits (Fin.castAdd 15 (formula.clauses.get row).2.1))
        (bits (Fin.castAdd 15 (formula.clauses.get row).2.2)))
  simp_rw [crossoverSpliceEntry_eval formula first second bits h]
  simp [clauseEntry]

/-- Satisfaction of the appended twelve clauses is satisfaction of
the fixed seventeen-bit crossover under its variable map. -/
theorem crossoverClauses_satisfies_iff
    (formula : PositiveOneInThreeCNF)
    (x y : Fin formula.varCount)
    (bits : Fin (formula.varCount + 15) → Bool) :
    (∀ clause ∈ crossoverClauses x y,
      OneInThree (bits clause.1) (bits clause.2.1)
        (bits clause.2.2)) ↔
      oneInThreeCrossoverFormula.Satisfies
        (bits ∘ crossoverVariableMap x y) := by
  constructor
  · intro h clause hc
    exact h (mapClause (crossoverVariableMap x y) clause)
      (List.mem_map.mpr ⟨clause, hc, rfl⟩)
  · intro h clause hc
    obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hc
    exact h old hmem

/-- At every Boolean assignment, the spliced formula is equivalent to
adjoining the crossover without changing the old occurrences. The
crossover's copied-port equations justify the replacement. -/
theorem spliceCrossover_satisfies_iff_adjoin
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (bits : Fin (formula.varCount + 15) → Bool) :
    (formula.spliceCrossover first second).Satisfies bits ↔
      (formula.adjoinCrossover
        (formula.occurrenceVariable first)
        (formula.occurrenceVariable second)).Satisfies bits := by
  rw [adjoinCrossover_satisfies_iff]
  change (∀ clause ∈
      formula.crossoverSpliceClauses first second ++
        crossoverClauses (formula.occurrenceVariable first)
          (formula.occurrenceVariable second),
      OneInThree (bits clause.1) (bits clause.2.1)
        (bits clause.2.2)) ↔ _
  rw [List.forall_mem_append, crossoverClauses_satisfies_iff]
  constructor
  · rintro ⟨hold, hgadget⟩
    exact ⟨(crossoverSpliceClauses_satisfies_iff
      formula first second bits hgadget).1 hold, hgadget⟩
  · rintro ⟨hold, hgadget⟩
    exact ⟨(crossoverSpliceClauses_satisfies_iff
      formula first second bits hgadget).2 hold, hgadget⟩

/-- Replacing two numbered literal occurrences with a planar
crossover is parsimonious at the formula level. No embedding of a
larger incidence graph is claimed here. -/
theorem spliceCrossover_count
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    (formula.spliceCrossover first second).count =
      formula.count := by
  classical
  calc
    (formula.spliceCrossover first second).count =
        (formula.adjoinCrossover
          (formula.occurrenceVariable first)
          (formula.occurrenceVariable second)).count := by
      unfold count
      apply Finset.sum_congr rfl
      intro bits _
      have hiff := spliceCrossover_satisfies_iff_adjoin
        formula first second bits
      by_cases hleft : (formula.spliceCrossover first second).Satisfies bits
      · have hright := hiff.mp hleft
        simp [hleft, hright]
      · have hright := not_congr hiff |>.mp hleft
        simp [hleft, hright]
    _ = formula.count := adjoinCrossover_count formula _ _

end PositiveOneInThreeCNF

end Undec.Core.Holant.Problem
