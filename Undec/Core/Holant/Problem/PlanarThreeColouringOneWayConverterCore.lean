module

public import Undec.Core.Holant.Problem.PlanarThreeColouringExclusiveCrossover

/-!
# A physical one-way colour-converter core

Barbanchon's Figure 14 uses a planar one-way dark converter whose four
terminal colours obey `(white, white)`, `(black, black)`, or
`(black, gray)` when the ordered reference pair is `(black, gray)`.
This file gives a smaller seven-vertex plane graph with exactly that
terminal relation and one internal colouring per allowed tuple.

This core does **not** itself have the two sector reference-pair outputs
of Figure 14. Supplying those physical outputs with the right cyclic
placement is a separate construction; this file makes no such claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Ten edges, with directed darts in consecutive pairs. Vertices
`0,1,2,3` are respectively `x,t,b,g`; vertices `4,5,6` are private.
The edges are `xg,x6,t4,t6,bg,b5,g5,g6,45,46`. -/
def oneWayConverterCoreCode : MapCode where
  dartCount := 20
  rotation := ![2, 9, 0, 15, 6, 18, 4, 3, 10, 12,
    8, 17, 14, 11, 1, 19, 5, 13, 16, 7]
  pairing := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8,
    11, 10, 13, 12, 15, 14, 17, 16, 19, 18]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem oneWayConverterCoreCode_isPlane :
    oneWayConverterCoreCode.IsPlane := by decide

def oneWayConverterCoreInput : PlanarPottsInput :=
  ⟨oneWayConverterCoreCode, oneWayConverterCoreCode_isPlane⟩

/-- Source-vertex label for each directed dart of the physical map. -/
def oneWayConverterCoreVertex : Fin 20 → Fin 7 :=
  ![0, 3, 0, 6, 1, 4, 1, 6, 2, 3,
    2, 5, 3, 5, 3, 6, 4, 5, 4, 6]

/-- The ten genuine edge inequalities of the core. -/
def OneWayConverterCoreEdges (c : Fin 7 → Fin 3) : Prop :=
  c 0 ≠ c 3 ∧ c 0 ≠ c 6 ∧ c 1 ≠ c 4 ∧ c 1 ≠ c 6 ∧
  c 2 ≠ c 3 ∧ c 2 ≠ c 5 ∧ c 3 ≠ c 5 ∧ c 3 ≠ c 6 ∧
  c 4 ≠ c 5 ∧ c 4 ≠ c 6

instance (c : Fin 7 → Fin 3) : Decidable (OneWayConverterCoreEdges c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The physical flag colouring induced by a vertex-colour table. -/
def oneWayConverterCoreFlagColour (c : Fin 7 → Fin 3) :
    Fin 20 → Fin 3 := c ∘ oneWayConverterCoreVertex

/-- Read one dart from each of the seven actual rotation orbits. -/
def oneWayConverterCoreExtract (colour : Fin 20 → Fin 3) :
    Fin 7 → Fin 3 :=
  ![colour 0, colour 4, colour 8, colour 1,
    colour 5, colour 11, colour 7]

theorem oneWayConverterCoreExtract_flagColour
    (c : Fin 7 → Fin 3) :
    oneWayConverterCoreExtract (oneWayConverterCoreFlagColour c) = c := by
  funext vertex
  fin_cases vertex <;>
    rfl

theorem oneWayConverterCoreFlagColour_extract
    (colour : Fin 20 → Fin 3)
    (hproper : ProperThreeColouring oneWayConverterCoreCode colour) :
    oneWayConverterCoreFlagColour
      (oneWayConverterCoreExtract colour) = colour := by
  have h0 := hproper.1 (0 : Fin 20)
  have h1 := hproper.1 (1 : Fin 20)
  have h2 := hproper.1 (2 : Fin 20)
  have h3 := hproper.1 (3 : Fin 20)
  have h4 := hproper.1 (4 : Fin 20)
  have h5 := hproper.1 (5 : Fin 20)
  have h6 := hproper.1 (6 : Fin 20)
  have h7 := hproper.1 (7 : Fin 20)
  have h8 := hproper.1 (8 : Fin 20)
  have h9 := hproper.1 (9 : Fin 20)
  have h10 := hproper.1 (10 : Fin 20)
  have h11 := hproper.1 (11 : Fin 20)
  have h12 := hproper.1 (12 : Fin 20)
  have h13 := hproper.1 (13 : Fin 20)
  have h14 := hproper.1 (14 : Fin 20)
  have h15 := hproper.1 (15 : Fin 20)
  have h16 := hproper.1 (16 : Fin 20)
  have h17 := hproper.1 (17 : Fin 20)
  have h18 := hproper.1 (18 : Fin 20)
  have h19 := hproper.1 (19 : Fin 20)
  simp [oneWayConverterCoreCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  funext dart
  fin_cases dart <;>
    simp_all [oneWayConverterCoreFlagColour,
      oneWayConverterCoreVertex, oneWayConverterCoreExtract]

theorem oneWayConverterCoreFlagColour_proper_iff
    (c : Fin 7 → Fin 3) :
    ProperThreeColouring oneWayConverterCoreCode
      (oneWayConverterCoreFlagColour c) ↔
      OneWayConverterCoreEdges c := by
  constructor
  · intro h
    unfold OneWayConverterCoreEdges
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (0 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (2 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (4 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (6 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (8 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (10 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (12 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (14 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (16 : Fin 20)).symm
    · simpa [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using (h.2 (18 : Fin 20)).symm
  · intro h
    constructor
    · intro dart
      fin_cases dart <;>
        rfl
    · intro dart
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      fin_cases dart <;>
        simp [oneWayConverterCoreCode, oneWayConverterCoreFlagColour,
          oneWayConverterCoreVertex, h0, h1, h2, h3, h4, h5,
          h6, h7, h8, h9, ne_comm]

/-- Every proper colouring of the literal plane map, including all
twenty flags, is uniquely represented by its seven vertex colours. -/
def oneWayConverterCoreColouringEquiv :
    {colour : Fin 20 → Fin 3 //
      ProperThreeColouring oneWayConverterCoreCode colour} ≃
    {vertexColour : Fin 7 → Fin 3 //
      OneWayConverterCoreEdges vertexColour} where
  toFun colour := ⟨oneWayConverterCoreExtract colour.1, by
    apply (oneWayConverterCoreFlagColour_proper_iff _).mp
    rw [oneWayConverterCoreFlagColour_extract colour.1 colour.2]
    exact colour.2⟩
  invFun vertexColour :=
    ⟨oneWayConverterCoreFlagColour vertexColour.1,
      (oneWayConverterCoreFlagColour_proper_iff _).mpr
        vertexColour.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact oneWayConverterCoreFlagColour_extract colour.1 colour.2
  right_inv vertexColour := by
    apply Subtype.ext
    exact oneWayConverterCoreExtract_flagColour vertexColour.1

/-- For fixed public colours, only the three private vertex colours
remain to be assigned. -/
def OneWayConverterCoreFibre (black gray x t : Fin 3) :=
  {privateColour : Fin 3 → Fin 3 //
    OneWayConverterCoreEdges
      (![x, t, black, gray,
        privateColour 0, privateColour 1, privateColour 2] :
        Fin 7 → Fin 3)}

instance (black gray x t : Fin 3) :
    Fintype (OneWayConverterCoreFibre black gray x t) :=
  Subtype.fintype _

/-- The exact one-way dark relation, including the distinguished third
colour and the order of the input and output terminals. -/
def OneWayConverterCoreRelation
    (black gray x t : Fin 3) : Prop :=
  black ≠ gray ∧
    ((x = thirdColour black gray ∧
        t = thirdColour black gray) ∨
      (x = black ∧ (t = black ∨ t = gray)))

instance (black gray x t : Fin 3) :
    Decidable (OneWayConverterCoreRelation black gray x t) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Every allowed terminal tuple has exactly one internal colouring;
every forbidden tuple has none. In particular the fibre is not merely
nonempty: no hidden multiplicative factor is introduced. -/
theorem oneWayConverterCoreFibre_card
    (black gray x t : Fin 3) :
    Fintype.card (OneWayConverterCoreFibre black gray x t) =
      if OneWayConverterCoreRelation black gray x t then 1 else 0 := by
  fin_cases black <;> fin_cases gray <;>
    fin_cases x <;> fin_cases t <;>
    decide

/-- All actual proper flag colourings with prescribed terminal colours.
The four physical representatives are darts `0,4,8,1`. -/
def OneWayConverterCorePhysicalFibre (black gray x t : Fin 3) :=
  {colour : Fin 20 → Fin 3 //
    ProperThreeColouring oneWayConverterCoreCode colour ∧
      colour 0 = x ∧ colour 4 = t ∧
      colour 8 = black ∧ colour 1 = gray}

private def OneWayConverterCoreVertexFibre (black gray x t : Fin 3) :=
  {c : Fin 7 → Fin 3 // OneWayConverterCoreEdges c ∧
    c 0 = x ∧ c 1 = t ∧ c 2 = black ∧ c 3 = gray}

private def oneWayConverterCorePhysicalVertexEquiv
    (black gray x t : Fin 3) :
    OneWayConverterCorePhysicalFibre black gray x t ≃
      OneWayConverterCoreVertexFibre black gray x t where
  toFun colour :=
    ⟨oneWayConverterCoreExtract colour.1,
      (oneWayConverterCoreFlagColour_proper_iff _).mp
        (by rw [oneWayConverterCoreFlagColour_extract colour.1
          colour.2.1]; exact colour.2.1),
      by simpa [oneWayConverterCoreExtract] using colour.2.2.1,
      by simpa [oneWayConverterCoreExtract] using colour.2.2.2.1,
      by simpa [oneWayConverterCoreExtract] using colour.2.2.2.2.1,
      by simpa [oneWayConverterCoreExtract] using colour.2.2.2.2.2⟩
  invFun c :=
    ⟨oneWayConverterCoreFlagColour c.1,
      (oneWayConverterCoreFlagColour_proper_iff _).mpr c.2.1,
      by simpa [oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using c.2.2.1,
      by simpa [oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using c.2.2.2.1,
      by simpa [oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using c.2.2.2.2.1,
      by simpa [oneWayConverterCoreFlagColour,
        oneWayConverterCoreVertex] using c.2.2.2.2.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact oneWayConverterCoreFlagColour_extract colour.1 colour.2.1
  right_inv c := by
    apply Subtype.ext
    exact oneWayConverterCoreExtract_flagColour c.1

private def oneWayConverterCoreVertexPrivateEquiv
    (black gray x t : Fin 3) :
    OneWayConverterCoreVertexFibre black gray x t ≃
      OneWayConverterCoreFibre black gray x t where
  toFun c := by
    let privateColour : Fin 3 → Fin 3 := ![c.1 4, c.1 5, c.1 6]
    have htable :
        (![x, t, black, gray,
          privateColour 0, privateColour 1, privateColour 2] :
          Fin 7 → Fin 3) = c.1 := by
      funext vertex
      fin_cases vertex <;>
        simp [privateColour, c.2.2.1, c.2.2.2.1,
          c.2.2.2.2.1, c.2.2.2.2.2]
    exact ⟨privateColour, htable ▸ c.2.1⟩
  invFun privateColour :=
    ⟨(![x, t, black, gray,
        privateColour.1 0, privateColour.1 1,
        privateColour.1 2] : Fin 7 → Fin 3),
      privateColour.2, rfl, rfl, rfl, rfl⟩
  left_inv c := by
    apply Subtype.ext
    funext vertex
    fin_cases vertex <;>
      simp [c.2.2.1, c.2.2.2.1,
        c.2.2.2.2.1, c.2.2.2.2.2]
  right_inv privateColour := by
    apply Subtype.ext
    funext vertex
    fin_cases vertex <;> rfl

/-- The exact physical colouring fibre of the numbered 20-dart
converter is the three-private-vertex fibre. This discharges the
potential gap between a vertex-table calculation and all genuine
flag colourings of the official plane map. -/
@[no_expose]
def oneWayConverterCorePhysicalFibreEquiv
    (black gray x t : Fin 3) :
    OneWayConverterCorePhysicalFibre black gray x t ≃
      OneWayConverterCoreFibre black gray x t :=
  (oneWayConverterCorePhysicalVertexEquiv black gray x t).trans
    (oneWayConverterCoreVertexPrivateEquiv black gray x t)

theorem oneWayConverterCorePhysicalFibre_card
    (black gray x t : Fin 3) :
    Nat.card (OneWayConverterCorePhysicalFibre black gray x t) =
      if OneWayConverterCoreRelation black gray x t then 1 else 0 := by
  rw [Nat.card_congr
    (oneWayConverterCorePhysicalFibreEquiv black gray x t)]
  simpa only [Nat.card_eq_fintype_card] using
    oneWayConverterCoreFibre_card black gray x t

/-- A genuinely proper physical converter colouring entails exactly
the stated one-way terminal relation. -/
theorem oneWayConverterCorePhysical_relation
    (black gray x t : Fin 3)
    (colour : OneWayConverterCorePhysicalFibre black gray x t) :
    OneWayConverterCoreRelation black gray x t := by
  classical
  letI : Fintype (OneWayConverterCorePhysicalFibre black gray x t) :=
    Subtype.fintype _
  have hpos : 0 < Nat.card
      (OneWayConverterCorePhysicalFibre black gray x t) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨colour⟩
  rw [oneWayConverterCorePhysicalFibre_card] at hpos
  by_cases hrel : OneWayConverterCoreRelation black gray x t
  · exact hrel
  · simp [hrel] at hpos

/-- There is exactly one complete physical converter colouring for
every allowed terminal tuple. -/
theorem oneWayConverterCorePhysical_exists_unique
    (black gray x t : Fin 3)
    (hrel : OneWayConverterCoreRelation black gray x t) :
    ∃ colour : OneWayConverterCorePhysicalFibre black gray x t,
      ∀ other, other = colour := by
  classical
  letI : Fintype (OneWayConverterCorePhysicalFibre black gray x t) :=
    Subtype.fintype _
  apply Fintype.card_eq_one_iff.mp
  have hcard := oneWayConverterCorePhysicalFibre_card
    black gray x t
  simpa only [Nat.card_eq_fintype_card, ite_eq_left hrel] using hcard

end Undec.Core.Holant.Problem
