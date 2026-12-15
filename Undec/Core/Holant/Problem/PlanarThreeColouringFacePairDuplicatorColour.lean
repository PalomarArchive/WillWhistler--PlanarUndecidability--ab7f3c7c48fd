module

public import Undec.Core.Holant.Problem.PlanarThreeColouringFacePairDuplicator

/-!
# Exact colouring law of the facewise three-pair cell

The six rim vertices are consecutive ports on one face. Every proper
colouring gives the cyclic sequence `(a,b,a,b,a,b)` for some `a ≠ b`;
the centre is the forced third colour. Thus each ordered pair of
distinct colours has exactly one local extension.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Assign the six boundary colours and the centre colour to the darts. -/
def facePairRawColour (a b c d e f centre : Fin 3) :
    Fin 24 → Fin 3 :=
  ![a, b, b, c, c, d, d, e, e, f, f, a,
    a, centre, b, centre, c, centre,
    d, centre, e, centre, f, centre]

private theorem facePairRawColour_proper_iff
    (a b c d e f centre : Fin 3) :
    ProperThreeColouring facePairDuplicatorCode
      (facePairRawColour a b c d e f centre) ↔
      b ≠ a ∧ c ≠ b ∧ d ≠ c ∧ e ≠ d ∧ f ≠ e ∧ a ≠ f ∧
      centre ≠ a ∧ centre ≠ b ∧ centre ≠ c ∧
      centre ≠ d ∧ centre ≠ e ∧ centre ≠ f := by
  constructor
  · intro h
    exact ⟨by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (0 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (2 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (4 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (6 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (8 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (10 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (12 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (14 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (16 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (18 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (20 : Fin 24),
      by simpa [facePairDuplicatorCode, facePairRawColour] using h.2 (22 : Fin 24)⟩
  · rintro ⟨hab, hbc, hcd, hde, hef, hfa,
      hma, hmb, hmc, hmd, hme, hmf⟩
    constructor
    · intro dart
      fin_cases dart <;> rfl
    · intro dart
      fin_cases dart <;>
        simp_all [facePairDuplicatorCode, facePairRawColour, ne_comm]

private theorem facePairColour_normalize
    (colour : Fin 24 → Fin 3)
    (hrotation : ∀ dart, colour (facePairDuplicatorCode.rotation dart) = colour dart) :
    colour = facePairRawColour
      (colour 0) (colour 2) (colour 4)
      (colour 6) (colour 8) (colour 10) (colour 13) := by
  have h0 := hrotation (0 : Fin 24)
  have h1 := hrotation (1 : Fin 24)
  have h2 := hrotation (2 : Fin 24)
  have h3 := hrotation (3 : Fin 24)
  have h4 := hrotation (4 : Fin 24)
  have h5 := hrotation (5 : Fin 24)
  have h6 := hrotation (6 : Fin 24)
  have h7 := hrotation (7 : Fin 24)
  have h8 := hrotation (8 : Fin 24)
  have h9 := hrotation (9 : Fin 24)
  have h10 := hrotation (10 : Fin 24)
  have h11 := hrotation (11 : Fin 24)
  have h13 := hrotation (13 : Fin 24)
  have h15 := hrotation (15 : Fin 24)
  have h17 := hrotation (17 : Fin 24)
  have h19 := hrotation (19 : Fin 24)
  have h21 := hrotation (21 : Fin 24)
  simp [facePairDuplicatorCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h19 h21
  funext dart
  fin_cases dart <;>
    simp [facePairRawColour, h0, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11, h13, h15, h17, h19, h21]

private theorem same_third_colour (a b c d : Fin 3)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  calc
    c = thirdColour a b := thirdColour_unique a b c hab hca hcb
    _ = d := (thirdColour_unique a b d hab hda hdb).symm

private theorem facePairRawColour_forced
    (a b c d e f centre : Fin 3)
    (h : ProperThreeColouring facePairDuplicatorCode
      (facePairRawColour a b c d e f centre)) :
    b ≠ a ∧ c = a ∧ d = b ∧ e = a ∧ f = b ∧
      centre = thirdColour a b := by
  obtain ⟨hba, hcb, hdc, hed, hfe, _, hma, hmb,
    hmc, hmd, hme, hmf⟩ :=
    (facePairRawColour_proper_iff a b c d e f centre).mp h
  have hca : c = a :=
    same_third_colour b centre c a hmb.symm hcb hmc.symm
      hba.symm hma.symm
  have hdb : d = b :=
    same_third_colour a centre d b hma.symm
      (hca ▸ hdc) hmd.symm hba hmb.symm
  have hea : e = a :=
    same_third_colour b centre e a hmb.symm
      (hdb ▸ hed) hme.symm hba.symm hma.symm
  have hfb : f = b :=
    same_third_colour a centre f b hma.symm
      (hea ▸ hfe) hmf.symm hba hmb.symm
  exact ⟨hba, hca, hdb, hea, hfb,
    thirdColour_unique a b centre hba.symm hma hmb⟩

/-- The unique full colouring with first boundary pair `(a,b)`. -/
def facePairDuplicatorColour (a b : Fin 3) : Fin 24 → Fin 3 :=
  facePairRawColour a b a b a b (thirdColour a b)

theorem facePairDuplicatorColour_proper (a b : Fin 3) (hne : a ≠ b) :
    ProperThreeColouring facePairDuplicatorCode
      (facePairDuplicatorColour a b) := by
  apply (facePairRawColour_proper_iff
    a b a b a b (thirdColour a b)).2
  have hthirdA := thirdColour_ne_first a b hne
  have hthirdB := thirdColour_ne_second a b hne
  exact ⟨hne.symm, hne, hne.symm, hne,
    hne.symm, hne, hthirdA, hthirdB,
    hthirdA, hthirdB, hthirdA, hthirdB⟩

/-- Every proper colouring is determined by its first boundary pair;
the other two pairs and the centre are forced. -/
theorem facePairDuplicatorColour_unique
    (colour : Fin 24 → Fin 3)
    (hproper : ProperThreeColouring facePairDuplicatorCode colour) :
    colour = facePairDuplicatorColour (colour 0) (colour 2) := by
  have hnormal := facePairColour_normalize colour hproper.1
  have hraw : ProperThreeColouring facePairDuplicatorCode
      (facePairRawColour (colour 0) (colour 2) (colour 4)
        (colour 6) (colour 8) (colour 10) (colour 13)) := by
    rw [← hnormal]
    exact hproper
  obtain ⟨_, hc, hd, he, hf, hm⟩ :=
    facePairRawColour_forced _ _ _ _ _ _ _ hraw
  simpa [facePairDuplicatorColour, hc, hd, he, hf, hm] using hnormal

/-- The two vertices of each pair, read in the certified outer-face
order. -/
def facePairDuplicatorFirstPort : Fin 3 → Fin 24 := ![0, 4, 8]
def facePairDuplicatorSecondPort : Fin 3 → Fin 24 := ![2, 6, 10]

theorem facePairDuplicator_ports (colour : Fin 24 → Fin 3)
    (hproper : ProperThreeColouring facePairDuplicatorCode colour)
    (slot : Fin 3) :
    colour (facePairDuplicatorFirstPort slot) = colour 0 ∧
      colour (facePairDuplicatorSecondPort slot) = colour 2 := by
  rw [facePairDuplicatorColour_unique colour hproper]
  fin_cases slot <;>
    simp [facePairDuplicatorFirstPort, facePairDuplicatorSecondPort,
      facePairDuplicatorColour, facePairRawColour]

/-- Exact local state space: one extension for each ordered pair of
distinct colours, with no hidden factor. -/
def facePairDuplicatorColouringEquiv :
    {colour : Fin 24 → Fin 3 //
      ProperThreeColouring facePairDuplicatorCode colour} ≃
    {pair : Fin 3 × Fin 3 // pair.1 ≠ pair.2} where
  toFun colour := ⟨(colour.val 0, colour.val 2), by
    have hedge := colour.property.2 (0 : Fin 24)
    have hvertex := colour.property.1 (1 : Fin 24)
    simp [facePairDuplicatorCode] at hedge hvertex
    rw [← hvertex] at hedge
    simpa using Ne.symm hedge⟩
  invFun pair := ⟨facePairDuplicatorColour pair.val.1 pair.val.2,
    facePairDuplicatorColour_proper pair.val.1 pair.val.2 pair.property⟩
  left_inv colour := by
    apply Subtype.ext
    exact (facePairDuplicatorColour_unique colour.val colour.property).symm
  right_inv pair := by
    apply Subtype.ext
    rfl

end Undec.Core.Holant.Problem
