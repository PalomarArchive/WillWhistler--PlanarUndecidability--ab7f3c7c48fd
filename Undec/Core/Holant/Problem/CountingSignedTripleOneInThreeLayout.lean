module

public import Undec.Core.Holant.Problem.CountingSignedExactTripleView
public import Undec.Core.Holant.Problem.CountingOneInThreeCNF
public import Undec.Core.Holant.Problem.CountingOneInThreeOrThree

/-!
# Numbered positive one-in-three compilation of signed triples

Each source sourceVar has one NOR-EQV block computing its complement.
Each signed clause has three NOR-EQV blocks computing and testing its
three-input OR. Two globally pinned bits supply the final false-output
test. The resulting positive formula has a fixed affine number of
variables and clauses, with every occurrence numbered explicitly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace SignedTripleCNF

variable (formula : SignedTripleCNF)

/-- Source variables, four bits per complement gate, twelve bits per
clause and two global pins. -/
def positiveVarCount : ℕ :=
  formula.varCount + formula.varCount * 4 +
    formula.clauses.length * 12 + 2

def inputSlot (sourceVar : Fin formula.varCount) :
    Fin formula.positiveVarCount :=
  ⟨sourceVar.val, by unfold positiveVarCount; omega⟩

/-- Slots `0,1,2,3` carry the NOR-EQV `e,n,i,j` witness. -/
def negationSlot (sourceVar : Fin formula.varCount)
    (slot : Fin 4) : Fin formula.positiveVarCount :=
  ⟨formula.varCount + 4 * sourceVar.val + slot.val, by
    unfold positiveVarCount
    have := sourceVar.isLt
    have := slot.isLt
    omega⟩

/-- Three four-bit NOR-EQV blocks per signed clause. -/
def clauseSlot (clause : Fin formula.clauses.length)
    (stage : Fin 3) (slot : Fin 4) :
    Fin formula.positiveVarCount :=
  ⟨formula.varCount + 4 * formula.varCount +
      12 * clause.val + 4 * stage.val + slot.val, by
    unfold positiveVarCount
    have := clause.isLt
    have := stage.isLt
    have := slot.isLt
    omega⟩

def trueSlot : Fin formula.positiveVarCount :=
  ⟨formula.positiveVarCount - 2, by
    unfold positiveVarCount
    omega⟩

def falseSlot : Fin formula.positiveVarCount :=
  ⟨formula.positiveVarCount - 1, by
    unfold positiveVarCount
    omega⟩

/-- A source literal reads either the source sourceVar or its unique
computed complement. -/
def literalSlot (literal : Fin formula.varCount × Bool) :
    Fin formula.positiveVarCount :=
  if literal.2 then formula.inputSlot literal.1
  else formula.negationSlot literal.1 1

def negationWitness
    (bits : Fin formula.positiveVarCount → Bool)
    (sourceVar : Fin formula.varCount) : NorEqvWitness :=
  ⟨bits (formula.negationSlot sourceVar 0),
    bits (formula.negationSlot sourceVar 1),
    bits (formula.negationSlot sourceVar 2),
    bits (formula.negationSlot sourceVar 3)⟩

def clauseWitness
    (bits : Fin formula.positiveVarCount → Bool)
    (clause : Fin formula.clauses.length) : OrThreeWitness :=
  ⟨⟨bits (formula.clauseSlot clause 0 0),
      bits (formula.clauseSlot clause 0 1),
      bits (formula.clauseSlot clause 0 2),
      bits (formula.clauseSlot clause 0 3)⟩,
    ⟨bits (formula.clauseSlot clause 1 0),
      bits (formula.clauseSlot clause 1 1),
      bits (formula.clauseSlot clause 1 2),
      bits (formula.clauseSlot clause 1 3)⟩,
    ⟨bits (formula.clauseSlot clause 2 0),
      bits (formula.clauseSlot clause 2 1),
      bits (formula.clauseSlot clause 2 2),
      bits (formula.clauseSlot clause 2 3)⟩⟩

def clauseAt (index : Fin formula.clauses.length) :
    SignedTriple formula.varCount :=
  formula.clauses.get index

/-- The three positive clauses defining one complement NOR gate. -/
def negationClauses (sourceVar : Fin formula.varCount) :
    List (Fin formula.positiveVarCount ×
      Fin formula.positiveVarCount × Fin formula.positiveVarCount) :=
  let x := formula.inputSlot sourceVar
  let e := formula.negationSlot sourceVar 0
  let n := formula.negationSlot sourceVar 1
  let i := formula.negationSlot sourceVar 2
  let j := formula.negationSlot sourceVar 3
  [(x, i, n), (x, j, n), (e, i, j)]

/-- The nine positive NOR-EQV clauses and the output pin for one
signed source clause. -/
def clauseClauses (clause : Fin formula.clauses.length) :
    List (Fin formula.positiveVarCount ×
      Fin formula.positiveVarCount × Fin formula.positiveVarCount) :=
  let source := formula.clauseAt clause
  let x := formula.literalSlot source.1
  let y := formula.literalSlot source.2.1
  let z := formula.literalSlot source.2.2
  let e₀ := formula.clauseSlot clause 0 0
  let n₀ := formula.clauseSlot clause 0 1
  let i₀ := formula.clauseSlot clause 0 2
  let j₀ := formula.clauseSlot clause 0 3
  let e₁ := formula.clauseSlot clause 1 0
  let n₁ := formula.clauseSlot clause 1 1
  let i₁ := formula.clauseSlot clause 1 2
  let j₁ := formula.clauseSlot clause 1 3
  let e₂ := formula.clauseSlot clause 2 0
  let n₂ := formula.clauseSlot clause 2 1
  let i₂ := formula.clauseSlot clause 2 2
  let j₂ := formula.clauseSlot clause 2 3
  [(x, i₀, n₀), (y, j₀, n₀), (e₀, i₀, j₀),
    (n₀, i₁, n₁), (n₀, j₁, n₁), (e₁, i₁, j₁),
    (n₁, i₂, n₂), (z, j₂, n₂), (e₂, i₂, j₂),
    (formula.trueSlot, n₂, n₂)]

/-- The full positive one-in-three formula, including global pins.
No planarity claim is made for this syntactic source conversion. -/
def positiveFormula : PositiveOneInThreeCNF where
  varCount := formula.positiveVarCount
  clauses := [(formula.trueSlot, formula.falseSlot,
      formula.falseSlot)] ++
    (List.ofFn (fun sourceVar : Fin formula.varCount =>
      formula.negationClauses sourceVar)).flatten ++
    (List.ofFn (fun clause : Fin formula.clauses.length =>
      formula.clauseClauses clause)).flatten

end SignedTripleCNF

end Undec.Core.Holant.Problem
