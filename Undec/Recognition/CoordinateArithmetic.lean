module

public import Undec.Recognition.RationalArithmetic
public import Undec.Statement.ClosedCode
public import Undec.Core.Holant.Statement.CoordinateArithmetic
public import TauCeti.Computability.Primrec.List

/-! Primitive recursion for exact arithmetic in a fixed presented coefficient field. -/

@[expose] public section

namespace Undec.Presentation

open Undec.Recognition

variable {q : ℕ}

local instance : Primcodable ℚ := ratPrimcodable

/-- Encode a presented-field element by its finite rational coordinate vector. -/
@[no_expose, instance_reducible] def coordinatePrimcodable (P : Presentation q) : Primcodable P.K :=
  Primcodable.ofEquiv (Fin P.dimension → ℚ) P.coordinates.toEquiv

variable (P : Presentation q)

local instance : Primcodable P.K := P.coordinatePrimcodable

private theorem coordinates_primrec : Primrec P.coordinates :=
  Primrec.of_equiv (e := P.coordinates.toEquiv)

private theorem coordinates_symm_primrec : Primrec P.coordinates.symm :=
  Primrec.of_equiv_symm (e := P.coordinates.toEquiv)

private theorem finite_coordinates {α : Type} [Primcodable α] {d : ℕ} {f : α → Fin d → ℚ}
    (coordinate : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁.mpr coordinate).comp Primrec.snd Primrec.fst).to₂

private theorem finite_sum {α : Type} [Primcodable α] {d : ℕ} {f : Fin d → α → ℚ}
    (terms : ∀ i, Primrec (f i)) : Primrec (fun x => ∑ i, f i x) :=
  ((Primrec.list_sum_of_add ratAdd_primrec).comp (Primrec.list_ofFn terms)).of_eq
    (fun x => List.sum_ofFn (f := fun i => f i x))

/-- Field addition is primitive recursive in the presentation's coordinates. -/
theorem fieldAdd_primrec : Primrec₂ ((· + ·) : P.K → P.K → P.K) := by
  open Primrec in
  let Input := P.K × P.K
  have a := (coordinates_primrec P).comp (fst : Primrec (Prod.fst : Input → _))
  have b := (coordinates_primrec P).comp (snd : Primrec (Prod.snd : Input → _))
  have summed : Primrec (fun p : Input => fun i : Fin P.dimension => P.coordinates p.1 i + P.coordinates p.2 i) :=
    finite_coordinates fun i => ratAdd_primrec.comp (fin_app.comp a (const i)) (fin_app.comp b (const i))
  refine ((coordinates_symm_primrec P).comp summed).to₂.of_eq fun x y => ?_
  apply P.coordinates.injective
  rw [P.coordinates.apply_symm_apply, map_add]
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

/-- Field multiplication uses only a fixed finite table of rational structure constants. -/
theorem fieldMul_primrec : Primrec₂ ((· * ·) : P.K → P.K → P.K) := by
  open Primrec in
  let Input := P.K × P.K
  have a := (coordinates_primrec P).comp (fst : Primrec (Prod.fst : Input → _))
  have b := (coordinates_primrec P).comp (snd : Primrec (Prod.snd : Input → _))
  have multiplied : Primrec (fun p : Input => P.toHolant.coordinateMul (P.coordinates p.1) (P.coordinates p.2)) :=
    finite_coordinates fun i => finite_sum fun j => finite_sum fun k =>
      ratMul_primrec.comp
        (ratMul_primrec.comp (fin_app.comp a (const j)) (fin_app.comp b (const k)))
        (const (P.toHolant.structureCoeff i j k))
  refine ((coordinates_symm_primrec P).comp multiplied).to₂.of_eq fun x y => ?_
  change P.toHolant.coordinates.symm (P.toHolant.coordinateMul (P.toHolant.coordinates x)
    (P.toHolant.coordinates y)) = _
  rw [P.toHolant.coordinateMul_symm]
  simp

end Undec.Presentation
