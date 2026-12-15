module

public import Undec.Core.Holant.Problem.PlanarThreeColouringTwoWayConverterDiamonds

/-!
# Full physical fibre of the paper's two-way converter

The two literal exclusive-crossing diamonds force six vertex colours.
The remaining four-vertex system is exactly the reduced fibre already
counted. This file connects that calculation to every proper colouring
of the actual 52-dart plane map, including all its private vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The unique fourteen-vertex table reconstructed from the four
remaining private colours and four fixed public terminals. -/
def twoWayFullVertexColour
    (black gray x t : Fin 3) (privateColour : Fin 4 → Fin 3) :
    Fin 14 → Fin 3 :=
  ![x, t, black, gray,
    privateColour 0, privateColour 1,
    privateColour 2, privateColour 3,
    black, privateColour 0,
    thirdColour (privateColour 0) black,
    privateColour 1, gray,
    thirdColour (privateColour 1) gray]

/-- Every real edge of the reconstructed table is proper precisely
when the four reduced private colours satisfy their twelve constraints. -/
theorem twoWayFullVertexColour_edges_iff
    (black gray x t : Fin 3) (privateColour : Fin 4 → Fin 3) :
    TwoWayConverterEdges
      (twoWayFullVertexColour black gray x t privateColour) ↔
      TwoWayReducedEdges black gray x t privateColour := by
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
    unfold TwoWayReducedEdges
    simpa [twoWayFullVertexColour] using
      And.intro h4.symm (And.intro h7.symm
        (And.intro h0 (And.intro h1
        (And.intro h2 (And.intro h3
        (And.intro h16.symm (And.intro h17
        (And.intro h12.symm (And.intro h13
        (And.intro h18 h19))))))))))
  · intro h
    rcases h with ⟨hiB, huG, hxI, hxU, htI, htU,
      hbK, hkI, hkU, huKp, hkpI, hkpG⟩
    have htopI := thirdColour_ne_first
      (privateColour 0) black hiB
    have htopB := thirdColour_ne_second
      (privateColour 0) black hiB
    have hbotU := thirdColour_ne_first
      (privateColour 1) gray huG
    have hbotG := thirdColour_ne_second
      (privateColour 1) gray huG
    simp [TwoWayConverterEdges, twoWayFullVertexColour,
      hiB, huG, hxI, hxU, htI, htU, hkI,
      huKp, hkpI, hkpG,
      hiB.symm, huG.symm, hbK.symm, hkU.symm,
      htopI.symm, htopB.symm,
      hbotU.symm, hbotG.symm]

private def TwoWayVertexFibre (black gray x t : Fin 3) :=
  {c : Fin 14 → Fin 3 // TwoWayConverterEdges c ∧
    c 0 = x ∧ c 1 = t ∧ c 2 = black ∧ c 3 = gray}

private theorem twoWayVertexFibre_reconstruct
    (black gray x t : Fin 3)
    (c : TwoWayVertexFibre black gray x t) :
    c.1 = twoWayFullVertexColour black gray x t
      ![c.1 4, c.1 5, c.1 6, c.1 7] := by
  obtain ⟨htop9, htop8, htop10⟩ :=
    twoWayTopDiamond_forced c.1 c.2.1
  obtain ⟨hbot11, hbot12, hbot13⟩ :=
    twoWayBottomDiamond_forced c.1 c.2.1
  funext vertex
  fin_cases vertex <;>
    simp [twoWayFullVertexColour, c.2.2.1,
      c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2,
      htop9, htop8, htop10, hbot11,
      hbot13, hbot12.symm]

/-- The two diamond laws give an exact equivalence, rather than only
an equality of cardinalities, between all fourteen-vertex colourings
and the four remaining reduced private colours. -/
private def twoWayVertexReducedEquiv
    (black gray x t : Fin 3) :
    TwoWayVertexFibre black gray x t ≃
      TwoWayReducedFibre black gray x t where
  toFun c := by
    let privateColour : Fin 4 → Fin 3 :=
      ![c.1 4, c.1 5, c.1 6, c.1 7]
    have hfull : TwoWayConverterEdges
        (twoWayFullVertexColour black gray x t privateColour) := by
      rw [← twoWayVertexFibre_reconstruct black gray x t c]
      exact c.2.1
    exact ⟨privateColour,
      (twoWayFullVertexColour_edges_iff
        black gray x t privateColour).mp hfull⟩
  invFun privateColour :=
    ⟨twoWayFullVertexColour black gray x t privateColour.1,
      (twoWayFullVertexColour_edges_iff _ _ _ _ _).mpr
        privateColour.2,
      rfl, rfl, rfl, rfl⟩
  left_inv c := by
    apply Subtype.ext
    exact (twoWayVertexFibre_reconstruct black gray x t c).symm
  right_inv privateColour := by
    apply Subtype.ext
    funext vertex
    fin_cases vertex <;> rfl

/-- Proper colourings of the real 52-dart plane map with prescribed
colours at the four certified outer-face terminals `x,b,x',g`. -/
def TwoWayConverterPhysicalFibre (black gray x t : Fin 3) :=
  {colour : Fin 52 → Fin 3 //
    ProperThreeColouring twoWayConverterCode colour ∧
      colour 0 = x ∧ colour 10 = black ∧
      colour 6 = t ∧ colour 14 = gray}

private def twoWayPhysicalVertexEquiv
    (black gray x t : Fin 3) :
    TwoWayConverterPhysicalFibre black gray x t ≃
      TwoWayVertexFibre black gray x t where
  toFun colour := by
    have ht : colour.1 4 = t := by
      have hrot := colour.2.1.1 (4 : Fin 52)
      have hstep : colour.1 6 = colour.1 4 := by
        simpa [twoWayConverterCode] using hrot
      exact hstep.symm.trans colour.2.2.2.2.1
    have hb : colour.1 8 = black := by
      have hrot := colour.2.1.1 (8 : Fin 52)
      have hstep : colour.1 10 = colour.1 8 := by
        simpa [twoWayConverterCode] using hrot
      exact hstep.symm.trans colour.2.2.2.1
    exact ⟨twoWayConverterExtract colour.1,
      (twoWayConverterFlagColour_proper_iff _).mp
        (by rw [twoWayConverterFlagColour_extract colour.1
          colour.2.1]; exact colour.2.1),
      by simpa [twoWayConverterExtract] using colour.2.2.1,
      by simpa [twoWayConverterExtract] using ht,
      by simpa [twoWayConverterExtract] using hb,
      by simpa [twoWayConverterExtract] using colour.2.2.2.2.2⟩
  invFun c :=
    ⟨twoWayConverterFlagColour c.1,
      (twoWayConverterFlagColour_proper_iff _).mpr c.2.1,
      by simpa [twoWayConverterFlagColour,
        twoWayConverterVertex] using c.2.2.1,
      by simpa [twoWayConverterFlagColour,
        twoWayConverterVertex] using c.2.2.2.2.1,
      by simpa [twoWayConverterFlagColour,
        twoWayConverterVertex] using c.2.2.2.1,
      by simpa [twoWayConverterFlagColour,
        twoWayConverterVertex] using c.2.2.2.2.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact twoWayConverterFlagColour_extract colour.1 colour.2.1
  right_inv c := by
    apply Subtype.ext
    exact twoWayConverterExtract_flagColour c.1

/-- A full proper colouring is equivalent to one of the four-colour
reduced states, with all actual outer-face terminal colours fixed. -/
@[no_expose]
def twoWayConverterPhysicalReducedEquiv
    (black gray x t : Fin 3) :
    TwoWayConverterPhysicalFibre black gray x t ≃
      TwoWayReducedFibre black gray x t :=
  (twoWayPhysicalVertexEquiv black gray x t).trans
    (twoWayVertexReducedEquiv black gray x t)

/-- The literal planar two-way converter has exactly one complete
physical colouring for each of the five paper configurations, and
zero for every other configuration, under a distinct ordered frame. -/
theorem twoWayConverterPhysicalFibre_card
    (black gray x t : Fin 3) (hbg : black ≠ gray) :
    Nat.card (TwoWayConverterPhysicalFibre black gray x t) =
      if TwoWayDarkRelation black gray x t then 1 else 0 := by
  rw [Nat.card_congr
    (twoWayConverterPhysicalReducedEquiv black gray x t)]
  simpa only [Nat.card_eq_fintype_card] using
    twoWayReducedFibre_card black gray x t hbg

end Undec.Core.Holant.Problem
