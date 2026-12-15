module

public import Undec.Core.Holant.Problem.PlanarPottsQFixedPalette
public import Undec.Core.Holant.Core.UnitIncidenceColouring

/-!
# q-state copy tensors and incidence spins

The argument is independent of the cardinality of the finite spin
set. A well-formed left copy tensor contributes one exactly when
all of its incidence colours agree. The finite-sum quotient then
leaves one spin per nonempty left vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open scoped Classical BigOperators

def qRowColours {e q : ℕ} (assignment : Fin e → Fin q)
    (row : Row e) : Fin row.ports.length → Fin q :=
  fun port => assignment (row.ports.get port)

theorem rowValue_qEquality
    {K : Type} [CommSemiring K]
    {e q : ℕ} (degrees : List ℕ)
    (assignment : Fin e → Fin q) (row : Row e)
    (hvalid : row.Valid
      (degrees.map (qEqualitySignature (K := K) q))) :
    rowValue (degrees.map (qEqualitySignature (K := K) q))
      assignment row =
        if QUniform (qRowColours assignment row) then 1 else 0 := by
  induction degrees generalizing row with
  | nil =>
      simp [Row.Valid] at hvalid
  | cons degree rest ih =>
      rcases row with ⟨label, ports⟩
      cases label with
      | zero =>
          have hlength : ports.length = degree := by
            simpa [Row.Valid, List.get_eq_getElem,
              List.getElem_cons_zero, qEqualitySignature]
              using hvalid.2
          subst degree
          simp [rowValue, qEqualitySignature,
            List.map_cons, List.get_eq_getElem,
            List.getElem_cons_zero]
          rfl
      | succ label =>
          have htail : (⟨label, ports⟩ : Row e).Valid
              (rest.map (qEqualitySignature (K := K) q)) := by
            rcases hvalid with ⟨hl, ha⟩
            refine ⟨by simpa using hl, ?_⟩
            simpa [List.get_eq_getElem,
              List.getElem_cons_succ] using ha
          have hstep :
              rowValue
                ((qEqualitySignature (K := K) q degree) ::
                  rest.map (qEqualitySignature q))
                assignment ⟨label + 1, ports⟩ =
              rowValue (rest.map (qEqualitySignature q))
                assignment ⟨label, ports⟩ := by
            simp [rowValue, List.get_eq_getElem,
              List.getElem_cons_succ]
          rw [List.map_cons, hstep]
          exact ih ⟨label, ports⟩ htail

theorem allRowsQUniform_iff {e q : ℕ}
    (rows : List (Row e)) (assignment : Fin e → Fin q) :
    (∀ row ∈ rows, QUniform (qRowColours assignment row)) ↔
      UniformOnRows rows assignment := by
  simpa only [UniformOnRows, QUniform, qRowColours] using
    (List.forall_mem_iff_get (l := rows)
      (p := fun row => QUniform (qRowColours assignment row)))

theorem holant_qFixedPalette_eq_leftSpinSum
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (code : RawCode)
    (hcode : code.WellFormed (qFixedPalette q v))
    (hnonempty : ∀ row : Fin code.left.length,
      0 < (code.left.get row).ports.length) :
    holant (qFixedPalette q v) code =
      ∑ spin : Fin code.left.length → Fin q,
        (code.right.map
          (rowValue (qFixedPalette q v).right
            (edgeColourOfVertices code.left hcode.2.2.1 spin))).prod := by
  classical
  calc
    holant (qFixedPalette q v) code =
        ∑ assignment : Fin code.edgeCount → Fin q,
          if UniformOnRows code.left assignment then
            (code.right.map
              (rowValue (qFixedPalette q v).right assignment)).prod
          else 0 := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      by_cases huniform : UniformOnRows code.left assignment
      · have hprod :
            (code.left.map
              (rowValue (qFixedPalette q v).left assignment)).prod = 1 := by
          apply List.prod_eq_one
          intro value hvalue
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
          have hvalue' := rowValue_qEquality [1, 3]
            assignment row (hcode.1 row hrow)
          have hr := ((allRowsQUniform_iff code.left assignment).2 huniform)
            row hrow
          simpa [qFixedPalette, hr] using hvalue'
        rw [ite_eq_left huniform, hprod, one_mul]
      · have hbad : ∃ row ∈ code.left,
            ¬ QUniform (qRowColours assignment row) := by
          by_contra h
          apply huniform
          exact (allRowsQUniform_iff code.left assignment).1 (by
            intro row hrow
            by_contra hnon
            exact h ⟨row, hrow, hnon⟩)
        obtain ⟨row, hrow, hnot⟩ := hbad
        have hprod :
            (code.left.map
              (rowValue (qFixedPalette q v).left assignment)).prod = 0 := by
          apply List.prod_eq_zero
          apply List.mem_map.mpr
          refine ⟨row, hrow, ?_⟩
          have hvalue' := rowValue_qEquality [1, 3]
            assignment row (hcode.1 row hrow)
          simpa [qFixedPalette, hnot] using hvalue'
        rw [ite_eq_right huniform, hprod]
        simp
    _ = _ := sum_uniformOnRows_eq_sum_vertexColours
      code.left hcode.2.2.1 hnonempty
      (fun assignment =>
        (code.right.map
          (rowValue (qFixedPalette q v).right assignment)).prod)

end Undec.Core.Holant.Problem.Potts
