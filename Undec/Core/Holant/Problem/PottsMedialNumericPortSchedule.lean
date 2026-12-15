module

public import Undec.Core.Holant.Problem.PottsMedialTurnSubdivision
public import Mathlib.Tactic

/-!
# Numeric ports for the width-u medial cable

The target has one edge for each source dart, own/successor role, and
strand index. A site row contains four consecutive width-u blocks.
The successor blocks run in reversed strand order: without this
reversal the width-u rotation system can have positive genus.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing

/-- One physical site-port incidence, before assigning a numeric edge
number. -/
abbrev CablePort (code : MapCode) (u : ℕ) :=
  (Fin code.dartCount × Bool) × Fin u

/-- Reverse the strand index on successor port blocks, retaining the
source dart and the own/successor role. -/
def cableSuccessorReversal
    (code : MapCode) (u : ℕ) :
    CablePort code u ≃ CablePort code u where
  toFun port :=
    (port.1, if port.1.2 then Fin.rev port.2 else port.2)
  invFun port :=
    (port.1, if port.1.2 then Fin.rev port.2 else port.2)
  left_inv := by
    rintro ⟨⟨dart, role⟩, strand⟩
    cases role <;> simp
  right_inv := by
    rintro ⟨⟨dart, role⟩, strand⟩
    cases role <;> simp

/-- A site port is numbered by its smaller source dart, a cyclic side
`0,1,2,3`, and a physical strand position. -/
noncomputable def siteCablePortEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    LowerEndpoint code.pairing × Fin (4 * u) ≃ CablePort code u := by
  let lower := LowerEndpoint code.pairing
  let side : lower × Fin 4 ≃ Fin code.dartCount × Bool :=
    ((Equiv.prodCongr (Equiv.refl lower)
      quarterTurnPortEquiv).trans
      (Equiv.prodComm lower (Bool × Bool))).trans
      (sitePortEquiv code hwell)
  exact
    ((Equiv.prodCongr (Equiv.refl lower)
      (finProdFinEquiv (m := 4) (n := u)).symm).trans
      (Equiv.prodAssoc lower (Fin 4) (Fin u)).symm).trans
      ((Equiv.prodCongr side (Equiv.refl (Fin u))).trans
        (cableSuccessorReversal code u))

/-- The own block at the representative keeps the physical strand
order. -/
theorem siteCablePortEquiv_side0
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : LowerEndpoint code.pairing)
    (strand : Fin u) :
    siteCablePortEquiv code hwell u
        (representative,
          finProdFinEquiv ((0 : Fin 4), strand)) =
      ((representative.val, false), strand) := by
  have hside : quarterTurnPortEquiv (0 : Fin 4) =
      (false, false) := by decide
  simp [siteCablePortEquiv, cableSuccessorReversal,
    hside, sitePortEquiv,
    boolProdLowerEndpointEquiv]

/-- The successor block at the representative reverses the physical
strand order. -/
theorem siteCablePortEquiv_side1
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : LowerEndpoint code.pairing)
    (strand : Fin u) :
    siteCablePortEquiv code hwell u
        (representative,
          finProdFinEquiv ((1 : Fin 4), strand)) =
      ((representative.val, true), Fin.rev strand) := by
  have hside : quarterTurnPortEquiv (1 : Fin 4) =
      (false, true) := by decide
  simp [siteCablePortEquiv, cableSuccessorReversal,
    hside, sitePortEquiv,
    boolProdLowerEndpointEquiv]

/-- The own block at the paired dart keeps physical strand order. -/
theorem siteCablePortEquiv_side2
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : LowerEndpoint code.pairing)
    (strand : Fin u) :
    siteCablePortEquiv code hwell u
        (representative,
          finProdFinEquiv ((2 : Fin 4), strand)) =
      ((code.pairing representative.val, false), strand) := by
  have hside : quarterTurnPortEquiv (2 : Fin 4) =
      (true, false) := by decide
  simp [siteCablePortEquiv, cableSuccessorReversal,
    hside, sitePortEquiv,
    boolProdLowerEndpointEquiv]

/-- The successor block at the paired dart also reverses physical
strand order. -/
theorem siteCablePortEquiv_side3
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : LowerEndpoint code.pairing)
    (strand : Fin u) :
    siteCablePortEquiv code hwell u
        (representative,
          finProdFinEquiv ((3 : Fin 4), strand)) =
      ((code.pairing representative.val, true), Fin.rev strand) := by
  have hside : quarterTurnPortEquiv (3 : Fin 4) =
      (true, true) := by decide
  simp [siteCablePortEquiv, cableSuccessorReversal,
    hside, sitePortEquiv,
    boolProdLowerEndpointEquiv]

/-- Numeric edge number of one physical cable port. -/
def cableEdgeEquiv
    (code : MapCode) (u : ℕ) :
    CablePort code u ≃ Fin ((code.dartCount * 2) * u) :=
  ((Equiv.prodCongr
      ((Equiv.prodCongr
          (Equiv.refl (Fin code.dartCount))
          finTwoEquiv.symm).trans finProdFinEquiv)
      (Equiv.refl (Fin u))).trans finProdFinEquiv)

/-- Each equality-turn row joins the own port for one source dart to
the successor port at its vertex predecessor. -/
noncomputable def turnCablePortEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    (Fin code.dartCount × Fin u) × Bool ≃ CablePort code u where
  toFun
    | ((dart, strand), false) => ((dart, false), strand)
    | ((dart, strand), true) =>
        (((code.rotationPermutation hwell).symm dart, true), strand)
  invFun
    | ((dart, false), strand) => ((dart, strand), false)
    | ((dart, true), strand) =>
        (((code.rotationPermutation hwell) dart, strand), true)
  left_inv := by
    rintro ⟨⟨dart, strand⟩, role⟩
    cases role
    · rfl
    · exact congrArg (fun x => ((x, strand), true))
        (by simp)
  right_inv := by
    rintro ⟨⟨dart, role⟩, strand⟩
    cases role
    · rfl
    · exact congrArg (fun x => ((x, true), strand))
        (by simpa using
          (code.rotationPermutation hwell).symm_apply_apply dart)

/-- The cable-level turn schedule is a bijection on all target edges.
This is the incidence fact needed for the right-shore `RawCode` rows. -/
noncomputable def turnNumericEdgeEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    (Fin code.dartCount × Fin u) × Bool ≃
      Fin ((code.dartCount * 2) * u) :=
  (turnCablePortEquiv code hwell u).trans
    (cableEdgeEquiv code u)

/-- The site schedule also uses every target edge exactly once. -/
noncomputable def siteNumericEdgeEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    LowerEndpoint code.pairing × Fin (4 * u) ≃
      Fin ((code.dartCount * 2) * u) :=
  (siteCablePortEquiv code hwell u).trans
    (cableEdgeEquiv code u)

end Undec.Core.Holant.Problem.PottsMedial
