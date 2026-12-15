module

public import Undec.Core.Holant.Problem.PottsMedialSortedSiteRows
public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Source.PermutationOrbitProductIdentity
public import Mathlib.Tactic

/-!
# Face decomposition of a medial cable

For width `n + 1`, the two boundary strands follow the source face
and vertex rotations. Each source dart and each of the other `n`
strand gaps contributes one two-cycle. This module records the exact
finite permutation and face count before transporting it to the
numeric bipartite code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Boundary-face, boundary-vertex, and internal lens ports of a
width-`n + 1` medial cable. -/
abbrev CableFacePiece (code : MapCode) (n : ℕ) :=
  (Fin code.dartCount ⊕ Fin code.dartCount) ⊕
    ((Fin code.dartCount × Fin n) × Bool)

/-- The interior `false` port is the own port at strand `j + 1`;
the interior `true` port is the successor port at strand `j` on
the source predecessor. -/
noncomputable def cableFacePieceEquiv
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ) :
    CableFacePiece code n ≃ CablePort code (n + 1) where
  toFun
    | .inl (.inl dart) => ((dart, false), 0)
    | .inl (.inr dart) => ((dart, true), Fin.last n)
    | .inr ((dart, gap), false) => ((dart, false), gap.succ)
    | .inr ((dart, gap), true) =>
        (((code.rotationPermutation hwell).symm dart, true), gap.castSucc)
  invFun
    | ((dart, false), strand) =>
        Fin.cases (.inl (.inl dart))
          (fun gap => .inr ((dart, gap), false)) strand
    | ((dart, true), strand) =>
        Fin.lastCases (.inl (.inr dart))
          (fun gap =>
            .inr (((code.rotationPermutation hwell) dart, gap), true)) strand
  left_inv := by
    intro piece
    rcases piece with ⟨dart | dart⟩ | ⟨⟨dart, gap⟩, role⟩
    · simp
    · simp only [Fin.lastCases_last]
    · cases role
      · rfl
      · simp
  right_inv := by
    rintro ⟨⟨dart, role⟩, strand⟩
    cases role
    · induction strand using Fin.cases with
      | zero => rfl
      | succ gap => rfl
    · induction strand using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]
      | cast gap =>
          simp only [Fin.lastCases_castSucc]
          exact congrArg (fun d => ((d, true), gap.castSucc))
            (by simpa only [MapCode.rotationPermutation_apply] using
              (code.rotationPermutation hwell).symm_apply_apply dart)

/-- On the two outer boundaries, a face follows the source face or
source vertex. Every internal lens flips its two ports. -/
noncomputable def cableFacePieceRotation
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ) :
    Equiv.Perm (CableFacePiece code n) :=
  Equiv.Perm.sumCongr
    (Equiv.Perm.sumCongr
      ((code.pairingPermutation hwell) *
        (code.rotationPermutation hwell).symm)
      (code.rotationPermutation hwell))
    (Equiv.prodCongr
      (Equiv.refl (Fin code.dartCount × Fin n))
      (Equiv.swap false true))

/-- The cable-face permutation on physical own/successor ports. -/
noncomputable def cableFaceRotation
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ) :
    Equiv.Perm (CablePort code (n + 1)) :=
  ((cableFacePieceEquiv code hwell n).symm.trans
      (cableFacePieceRotation code hwell n)).trans
    (cableFacePieceEquiv code hwell n)

/-- The cable has one extra lens face for every source dart and every
additional strand. -/
theorem cableFaceRotation_orbitCount
    (code : MapCode) (hwell : code.WellFormed) (n : ℕ) :
    orbitCount (cableFaceRotation code hwell n) =
      orbitCount
          (code.rotationPermutation hwell *
            code.pairingPermutation hwell) +
        orbitCount (code.rotationPermutation hwell) +
        code.dartCount * n := by
  have htransport := orbitCount_conj_equiv
    (cableFacePieceEquiv code hwell n)
    (fun piece => by simp [cableFaceRotation] :
      ∀ piece : CableFacePiece code n,
        cableFacePieceEquiv code hwell n
          (cableFacePieceRotation code hwell n piece) =
        cableFaceRotation code hwell n
          (cableFacePieceEquiv code hwell n piece))
  unfold cableFacePieceRotation at htransport
  rw [orbitCount_sumCongr, orbitCount_sumCongr] at htransport
  have hflip : orbitCount (Equiv.swap false true) = 1 := by
    have h := orbitCount_conj_equiv finTwoEquiv
      (by
        intro port
        fin_cases port <;> decide :
        ∀ port : Fin 2,
          finTwoEquiv (finRotate 2 port) =
            (Equiv.swap false true) (finTwoEquiv port))
    rw [orbitCount_finRotate] at h
    simpa using h.symm
  have hinterior :
      orbitCount ((Equiv.refl
          (Fin code.dartCount × Fin n)).prodCongr
            (Equiv.swap false true)) = code.dartCount * n := by
    have h := orbitCount_conj_equiv
      (Equiv.prodComm Bool (Fin code.dartCount × Fin n))
      (by
        rintro ⟨role, ⟨dart, gap⟩⟩
        rfl :
        ∀ point : Bool × (Fin code.dartCount × Fin n),
          Equiv.prodComm Bool (Fin code.dartCount × Fin n)
            (prodIdentity (β := Fin code.dartCount × Fin n)
              (Equiv.swap false true) point) =
          ((Equiv.refl (Fin code.dartCount × Fin n)).prodCongr
            (Equiv.swap false true))
            (Equiv.prodComm Bool (Fin code.dartCount × Fin n) point))
    rw [orbitCount_prodCongr_one, hflip] at h
    simpa using h.symm
  rw [hinterior] at htransport
  have hreverse := reverseFace_orbitCount
    (code.rotationPermutation hwell)
    (code.pairingPermutation hwell) hwell.2.1
  rw [hreverse] at htransport
  simpa using htransport.symm

end Undec.Core.Holant.Problem.PottsMedial
