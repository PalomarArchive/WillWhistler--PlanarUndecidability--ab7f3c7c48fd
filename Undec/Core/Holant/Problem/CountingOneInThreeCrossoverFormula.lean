module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossover
public import Undec.Core.Holant.Problem.CountingOneInThreeCNF

/-!
# A numbered twelve-clause one-in-three crossover

Boundary variables `x,y,x',y'` have indices `0,1,2,3`; the shared
equivalence output is `4`. The top, right, bottom, and left NOR-EQV gates
have private `(n,i,j)` triples `5–7`, `8–10`, `11–13`, and `14–16`.
Each gate contributes three positive one-in-three clauses. The literal
numbered formula has exactly the abstract crossover's satisfying states.
Its planar incidence embedding and physical source writer remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Four copies of the three-clause NOR-EQV gate sharing index `4`. -/
def oneInThreeCrossoverFormula : PositiveOneInThreeCNF where
  varCount := 17
  clauses :=
    [(0, 6, 5), (1, 7, 5), (4, 6, 7),
     (1, 9, 8), (2, 10, 8), (4, 9, 10),
     (2, 12, 11), (3, 13, 11), (4, 12, 13),
     (3, 15, 14), (0, 16, 14), (4, 15, 16)]

/-- Decode all numbered variables as the four-gate state. -/
def oneInThreeCrossoverStateOfBits (bits : Fin 17 → Bool) :
    OneInThreeCrossoverState where
  x := bits 0
  y := bits 1
  xPrime := bits 2
  yPrime := bits 3
  centre := bits 4
  top := ⟨bits 4, bits 5, bits 6, bits 7⟩
  right := ⟨bits 4, bits 8, bits 9, bits 10⟩
  bottom := ⟨bits 4, bits 11, bits 12, bits 13⟩
  left := ⟨bits 4, bits 14, bits 15, bits 16⟩

/-- Encode a structured state as the seventeen numbered bits. The
shared `e` field is `centre`; other witness fields have separate slots. -/
def oneInThreeCrossoverBitsOfState
    (state : OneInThreeCrossoverState) : Fin 17 → Bool :=
  ![state.x, state.y, state.xPrime, state.yPrime, state.centre,
    state.top.n, state.top.i, state.top.j,
    state.right.n, state.right.i, state.right.j,
    state.bottom.n, state.bottom.i, state.bottom.j,
    state.left.n, state.left.i, state.left.j]

/-- The numbered bits and structured state agree only when all four
gate equivalence outputs equal the shared centre. -/
theorem oneInThreeCrossoverStateOfBits_bitsOfState
    (state : OneInThreeCrossoverState)
    (hcentre : state.top.e = state.centre ∧
      state.right.e = state.centre ∧
      state.bottom.e = state.centre ∧
      state.left.e = state.centre) :
    oneInThreeCrossoverStateOfBits
      (oneInThreeCrossoverBitsOfState state) = state := by
  cases state with
  | mk x y xp yp centre top right bottom left =>
    rcases top with ⟨te, tn, ti, tj⟩
    rcases right with ⟨re, rn, ri, rj⟩
    rcases bottom with ⟨be, bn, bi, bj⟩
    rcases left with ⟨le, ln, li, lj⟩
    rcases hcentre with ⟨ht, hr, hb, hl⟩
    dsimp at ht hr hb hl
    subst te
    subst re
    subst be
    subst le
    rfl

theorem oneInThreeCrossoverBitsOfState_stateOfBits
    (bits : Fin 17 → Bool) :
    oneInThreeCrossoverBitsOfState
      (oneInThreeCrossoverStateOfBits bits) = bits := by
  funext index
  fin_cases index <;> rfl

/-- The twelve literal clauses are precisely the four gate predicates
and shared-output constraints. -/
theorem oneInThreeCrossoverFormula_satisfies_iff
    (bits : Fin 17 → Bool) :
    oneInThreeCrossoverFormula.Satisfies bits ↔
      (oneInThreeCrossoverStateOfBits bits).Valid := by
  change (∀ clause ∈
      ([(0, 6, 5), (1, 7, 5), (4, 6, 7),
        (1, 9, 8), (2, 10, 8), (4, 9, 10),
        (2, 12, 11), (3, 13, 11), (4, 12, 13),
        (3, 15, 14), (0, 16, 14), (4, 15, 16)] :
          List (Fin 17 × Fin 17 × Fin 17)),
      OneInThree (bits clause.1) (bits clause.2.1)
        (bits clause.2.2)) ↔ _
  simp only [List.forall_mem_cons]
  simp [OneInThreeCrossoverState.Valid,
    oneInThreeCrossoverStateOfBits, NorEqvValid]
  tauto

/-- Each input pair has exactly one satisfying seventeen-bit word. -/
theorem oneInThreeCrossoverFormula_unique_extension (x y : Bool) :
    ∃! bits : Fin 17 → Bool,
      bits 0 = x ∧ bits 1 = y ∧
        oneInThreeCrossoverFormula.Satisfies bits := by
  let canonical := oneInThreeCrossoverState x y
  refine ⟨oneInThreeCrossoverBitsOfState canonical, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_⟩
    apply (oneInThreeCrossoverFormula_satisfies_iff _).2
    rw [oneInThreeCrossoverStateOfBits_bitsOfState]
    · exact oneInThreeCrossoverState_valid x y
    · exact (oneInThreeCrossoverState_valid x y).2.2.2.2
  · intro bits ⟨hx, hy, hvalid⟩
    let state := oneInThreeCrossoverStateOfBits bits
    have hstate : state.Valid :=
      (oneInThreeCrossoverFormula_satisfies_iff bits).1 hvalid
    have hunique := oneInThreeCrossover_unique state hstate
    have hcanonical : state = canonical := by
      simpa [state, canonical, oneInThreeCrossoverStateOfBits,
        hx, hy] using hunique
    calc
      bits = oneInThreeCrossoverBitsOfState state :=
        (oneInThreeCrossoverBitsOfState_stateOfBits bits).symm
      _ = oneInThreeCrossoverBitsOfState canonical :=
        congrArg oneInThreeCrossoverBitsOfState hcanonical

/-- The concrete numbered formula and the structured crossover have
exactly the same satisfying states. -/
def oneInThreeCrossoverFormulaEquiv :
    {bits : Fin 17 → Bool //
      oneInThreeCrossoverFormula.Satisfies bits} ≃
    {state : OneInThreeCrossoverState // state.Valid} where
  toFun bits :=
    ⟨oneInThreeCrossoverStateOfBits bits.val,
      (oneInThreeCrossoverFormula_satisfies_iff bits.val).1 bits.property⟩
  invFun state :=
    ⟨oneInThreeCrossoverBitsOfState state.val,
      (oneInThreeCrossoverFormula_satisfies_iff _).2 (by
        rw [oneInThreeCrossoverStateOfBits_bitsOfState]
        · exact state.property
        · exact state.property.2.2.2.2)⟩
  left_inv bits := by
    apply Subtype.ext
    exact oneInThreeCrossoverBitsOfState_stateOfBits bits.val
  right_inv state := by
    apply Subtype.ext
    exact oneInThreeCrossoverStateOfBits_bitsOfState state.val
      state.property.2.2.2.2

/-- The seventeen-variable twelve-clause formula has four models,
one per ordered pair of crossing inputs. -/
theorem oneInThreeCrossoverFormula_count :
    oneInThreeCrossoverFormula.count = 4 := by
  classical
  letI : Fintype {bits : Fin 17 → Bool //
      oneInThreeCrossoverFormula.Satisfies bits} :=
    Subtype.fintype (oneInThreeCrossoverFormula.Satisfies)
  rw [PositiveOneInThreeCNF.count_eq_card]
  exact (Fintype.card_congr oneInThreeCrossoverFormulaEquiv).trans
    oneInThreeCrossover_card

end Undec.Core.Holant.Problem
