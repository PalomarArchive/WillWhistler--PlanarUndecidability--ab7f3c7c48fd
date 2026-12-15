module

public import Undec.Network.FiniteIndexSwitch

/-! The single term of the expansion when all constraint vertices are tiles. -/

@[expose] public section

namespace Undec

namespace Lettering

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- A constraint tile has exactly one supported tuple, with a nonzero coefficient. -/
structure TileCertificate (S : Signature Qbar q) where
  letters : Fin S.arity → Fin q
  scalar : Qbar
  scalar_ne_zero : scalar ≠ 0
  coefficient : ∀ a, L.coefficient S a = if a = letters then scalar else 0

noncomputable def tileCertificate {n : ℕ} (a : Fin n → Fin q) : L.TileCertificate (L.tile a) where
  letters := a
  scalar := 1
  scalar_ne_zero := one_ne_zero
  coefficient b := by
    change Fin n → Fin q at b
    by_cases same : b = a
    · subst b
      exact L.coefficient_tile a a
    · exact (L.coefficient_tile a b).trans ((ite_eq_right (Ne.symm same)).trans (ite_eq_right same).symm)

theorem TileCertificate.coefficient_ne_zero_iff {S : Signature Qbar q}
    (tile : L.TileCertificate S) (a : Fin S.arity → Fin q) :
    L.coefficient S a ≠ 0 ↔ a = tile.letters := by
  rw [tile.coefficient]
  split_ifs <;> simp_all [tile.scalar_ne_zero]

end Lettering

namespace Code

open Undec.Core.Holant.Bridge (card_ports_eq_count)
open Undec.Core.Holant.Problem.EdgeCSP (incidenceDegree portIncidenceMap
  portIncidenceMap_bijective_of_hasDegree_one)

variable (c : Code) {q : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)

/-- A port position at a constraint vertex. -/
abbrev LeftPort := Σ i : Fin c.left.length, Fin (c.left.get i).ports.length

/-- Every edge of a closed well-formed code has exactly one constraint port. -/
noncomputable def leftPortEquiv (h : c.WellFormed p) (closed : c.legs = []) :
    c.LeftPort ≃ Fin c.edgeCount :=
  Equiv.ofBijective
    (portIncidenceMap (fun i : Fin c.left.length => (c.left.get i).ports.length)
      (fun i => (c.left.get i).ports.get))
    (portIncidenceMap_bijective_of_hasDegree_one _ _ fun edge => by
      unfold incidenceDegree
      simp_rw [card_ports_eq_count]
      have count : (sidePorts c.left).count edge = 1 := by simpa [closed] using (h.2.2 edge).1
      rw [sidePorts, List.count_flatMap, ← Fin.sum_univ_fun_getElem] at count
      exact count)

/-- The unique letter dictated on each edge by its incident constraint tile. -/
noncomputable def tileAssignment (h : c.WellFormed p) (closed : c.legs = [])
    (tiles : ∀ i : Fin c.left.length, L.TileCertificate ((c.left.get i).listedTensor p.left)) :
    Fin c.edgeCount → Fin q :=
  fun edge => let port := (c.leftPortEquiv p h closed).symm edge
    (tiles port.1).letters port.2

theorem tileAssignment_onPorts (h : c.WellFormed p) (closed : c.legs = [])
    (tiles : ∀ i : Fin c.left.length, L.TileCertificate ((c.left.get i).listedTensor p.left))
    (i : Fin c.left.length) :
    (c.left.get i).onPorts (c.tileAssignment L p h closed tiles) = (tiles i).letters := by
  funext j
  change (tiles ((c.leftPortEquiv p h closed).symm
    ((c.leftPortEquiv p h closed) ⟨i, j⟩)).1).letters
      ((c.leftPortEquiv p h closed).symm ((c.leftPortEquiv p h closed) ⟨i, j⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The unique state of the letters reduces the evaluation to one product. -/
theorem holant_eq_tileProduct (h : c.WellFormed p) (closed : c.legs = [])
    (tiles : ∀ i : Fin c.left.length, L.TileCertificate ((c.left.get i).listedTensor p.left)) :
    holant p c = (∏ i : Fin c.left.length, (tiles i).scalar) *
      (c.right.map fun row => c.structuralFactor L p row (c.tileAssignment L p h closed tiles)).prod := by
  classical
  let a := c.tileAssignment L p h closed tiles
  rw [c.holant_expansion L p h closed, Finset.sum_eq_single a]
  · unfold configurationWeight
    congr 1
    rw [← Fin.prod_univ_fun_getElem c.left]
    apply Finset.prod_congr rfl
    intro i _
    change L.coefficient ((c.left.get i).listedTensor p.left) ((c.left.get i).onPorts a) = _
    exact ((tiles i).coefficient ((c.left.get i).onPorts a)).trans
      (ite_eq_left (c.tileAssignment_onPorts L p h closed tiles i))
  · intro b _ different
    by_contra nonzero
    have support := (c.configurationWeight_ne_zero_iff L p b).mp nonzero
    have same (i : Fin c.left.length) : (c.left.get i).onPorts b = (tiles i).letters :=
      ((tiles i).coefficient_ne_zero_iff L _).mp (support.1 _ (List.get_mem c.left i))
    apply different
    funext edge
    obtain ⟨⟨i, j⟩, rfl⟩ := (c.leftPortEquiv p h closed).surjective edge
    exact (congrFun (same i) j).trans
      (congrFun (c.tileAssignment_onPorts L p h closed tiles i) j).symm
  · simp

end Code

end Undec
