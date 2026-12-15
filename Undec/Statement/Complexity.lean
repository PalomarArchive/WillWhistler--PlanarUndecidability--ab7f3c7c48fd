module

public import Undec.Statement.Encoding
public import Undec.Statement.Planarity

/-! Algorithms and truth-table reductions for fixed finite palettes. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant

/-- The two input types for a finite palette agree on closed plane networks. -/
def planeInputHolantEquiv {d : ℕ} (P : Presentation d) (hp : P.palette.equalities = false) :
    PlaneInput P ≃ Statement.PlaneInput P.toHolant where
  toFun a :=
    ⟨a.val.toHolant, (a.val.wellFormed_toHolant_iff a.property.1 hp).mpr a.property.2.1,
      (a.val.isPlane_toHolant_iff a.property.1).mpr a.property.2.2⟩
  invFun a := by
    let c := Code.ofHolant a.val
    have h : c.legs = [] := rfl
    have hcode : c.toHolant = a.val := Code.toHolant_ofHolant a.val
    refine ⟨c, h, (c.wellFormed_toHolant_iff h hp).mp ?_, (c.isPlane_toHolant_iff h).mp ?_⟩
    · rw [hcode]
      exact a.property.1
    · rw [hcode]
      exact a.property.2
  left_inv a := Subtype.ext (Code.ofHolant_toHolant a.val a.property.1)
  right_inv a := Subtype.ext (Code.toHolant_ofHolant a.val)

@[simp] theorem encodePlaneInput_holantEquiv {d : ℕ} (P : Presentation d)
    (hp : P.palette.equalities = false) (a : PlaneInput P) :
    Statement.encodePlaneInput P.toHolant (planeInputHolantEquiv P hp a) =
      encodePlaneInput P a :=
  encodeRawCode_toHolant a.val

@[simp] theorem holant_holantEquiv {d : ℕ} (P : Presentation d)
    (hp : P.palette.equalities = false) (a : PlaneInput P) :
    Statement.holant P.toHolant.palette (planeInputHolantEquiv P hp a).val =
      holant P.palette a.val :=
  holant_toHolant hp a.val

theorem hasPolynomialTimeAlgorithm_toHolant_iff {d : ℕ} (P : Presentation d)
    (hp : P.palette.equalities = false) :
    Statement.HasPolynomialTimeAlgorithm P.toHolant ↔ HasPolynomialTimeAlgorithm P := by
  constructor
  · rintro ⟨m⟩
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
    simpa only [encodePlaneInput_holantEquiv, holant_holantEquiv, encodeValue_toHolant]
      using m.outputsFun (planeInputHolantEquiv P hp a)
  · rintro ⟨m⟩
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
    let e := planeInputHolantEquiv P hp
    rw [← e.apply_symm_apply a]
    simpa only [e, encodePlaneInput_holantEquiv, holant_holantEquiv, encodeValue_toHolant]
      using m.outputsFun (e.symm a)

/-- The verifier machine and witness length are shared by the two models. -/
def CountingProblem.toHolant (C : CountingProblem) : Statement.CountingProblem :=
  ⟨C.witnessLength, C.accepts, C.verifier⟩

/-- A core truth-table reduction can use its original query and recovery machines. -/
def TruthTableReduction.ofHolant {d : ℕ} {P : Presentation d}
    (hp : P.palette.equalities = false) {source : List Bool → ℕ}
    (R : Statement.TruthTableReduction P.toHolant source) : TruthTableReduction P source := by
  let convert := (planeInputHolantEquiv P hp).symm
  have hcode (a : Statement.PlaneInput P.toHolant) :
      encodePlaneInput P (convert a) = Statement.encodePlaneInput P.toHolant a := by
    simpa only [Equiv.apply_symm_apply, convert] using
      (encodePlaneInput_holantEquiv P hp (convert a)).symm
  have hval (a : Statement.PlaneInput P.toHolant) :
      holant P.palette (convert a).val = Statement.holant P.toHolant.palette a.val := by
    have hv := (holant_holantEquiv P hp (convert a)).symm
    rw [show planeInputHolantEquiv P hp (convert a) = a from
      (planeInputHolantEquiv P hp).apply_symm_apply a] at hv
    exact hv
  let queries (input : List Bool) := (R.queries input).map convert
  have hqueries (input : List Bool) :
      encodeList (encodePlaneInput P) (queries input) =
        Statement.encodeList (Statement.encodePlaneInput P.toHolant) (R.queries input) := by
    simp only [queries, encodeList, Statement.encodeList, List.flatMap_map, hcode]
  have hanswers (input : List Bool) :
      (queries input).map (fun a => holant P.palette a.val) =
        (R.queries input).map (fun a => Statement.holant P.toHolant.palette a.val) := by
    simp only [queries, List.map_map, Function.comp_def, hval]
    rfl
  refine ⟨queries, R.recover, ?_, R.recoveryPolynomialTime, ?_, ?_, ?_⟩
  · obtain ⟨m⟩ := R.queriesPolynomialTime
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun input => ?_⟩⟩
    rw [hqueries]
    exact m.outputsFun input
  · obtain ⟨bound, hbound⟩ := R.queryLengthBound
    refine ⟨bound, fun input => ?_⟩
    rw [hqueries]
    exact hbound input
  · obtain ⟨bound, hbound⟩ := R.responseLengthBound
    refine ⟨bound, fun input => ?_⟩
    rw [hanswers]
    exact hbound input
  · intro input
    rw [hanswers]
    exact R.correct input

theorem isTuringHard_of_holant {d : ℕ} {P : Presentation d} (hp : P.palette.equalities = false)
    (h : Statement.IsSharpPHard P.toHolant) : IsTuringHard P := by
  intro problem
  obtain ⟨R⟩ := h problem.toHolant
  exact Or.inl ⟨TruthTableReduction.ofHolant hp R⟩

end Undec
