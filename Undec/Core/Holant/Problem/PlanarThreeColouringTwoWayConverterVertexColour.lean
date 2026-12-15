module

public import Undec.Core.Holant.Problem.PlanarThreeColouringTwoWayConverterReducedFibre

/-!
# Vertex and full flag colourings of the physical two-way converter

Every proper colouring of the literal 52-dart plane map is a unique
colouring of its fourteen physical vertex orbits. The twenty-six
actual edge constraints are listed in the same order as the paired
numeric darts, so later fibre reductions cannot omit an edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The source vertex of each physical directed edge. -/
def twoWayConverterVertex : Fin 52 → Fin 14 := ![
  0, 4, 0, 5, 1, 9, 1, 11, 2, 4,
  2, 9, 2, 10, 3, 5, 3, 11, 3, 13,
  4, 8, 4, 10, 5, 6, 5, 7, 5, 12,
  5, 13, 6, 8, 6, 9, 7, 9, 7, 12,
  8, 9, 8, 10, 9, 10, 11, 12, 11, 13,
  12, 13]

/-- Read one representative of each physical vertex rotation orbit. -/
def twoWayConverterExtract (colour : Fin 52 → Fin 3) :
    Fin 14 → Fin 3 := ![
  colour 0, colour 4, colour 8, colour 14, colour 1, colour 3, colour 25, colour 27, colour 21, colour 5,
  colour 13, colour 7, colour 29, colour 19]

/-- A vertex colouring induces its full flag colouring. -/
def twoWayConverterFlagColour (c : Fin 14 → Fin 3) :
    Fin 52 → Fin 3 := c ∘ twoWayConverterVertex

/-- The exact twenty-six real edge inequalities. -/
def TwoWayConverterEdges (c : Fin 14 → Fin 3) : Prop :=
  c 0 ≠ c 4 ∧ c 0 ≠ c 5 ∧ c 1 ≠ c 9 ∧
  c 1 ≠ c 11 ∧ c 2 ≠ c 4 ∧ c 2 ≠ c 9 ∧
  c 2 ≠ c 10 ∧ c 3 ≠ c 5 ∧ c 3 ≠ c 11 ∧
  c 3 ≠ c 13 ∧ c 4 ≠ c 8 ∧ c 4 ≠ c 10 ∧
  c 5 ≠ c 6 ∧ c 5 ≠ c 7 ∧ c 5 ≠ c 12 ∧
  c 5 ≠ c 13 ∧ c 6 ≠ c 8 ∧ c 6 ≠ c 9 ∧
  c 7 ≠ c 9 ∧ c 7 ≠ c 12 ∧ c 8 ≠ c 9 ∧
  c 8 ≠ c 10 ∧ c 9 ≠ c 10 ∧ c 11 ≠ c 12 ∧
  c 11 ≠ c 13 ∧ c 12 ≠ c 13

instance (c : Fin 14 → Fin 3) : Decidable (TwoWayConverterEdges c) := by
  unfold TwoWayConverterEdges
  infer_instance

theorem twoWayConverterExtract_flagColour (c : Fin 14 → Fin 3) :
    twoWayConverterExtract (twoWayConverterFlagColour c) = c := by
  funext vertex
  fin_cases vertex <;> rfl

theorem twoWayConverterFlagColour_extract
    (colour : Fin 52 → Fin 3)
    (hproper : ProperThreeColouring twoWayConverterCode colour) :
    twoWayConverterFlagColour (twoWayConverterExtract colour) = colour := by
  have h0 := hproper.1 (0 : Fin 52)
  have h1 := hproper.1 (1 : Fin 52)
  have h2 := hproper.1 (2 : Fin 52)
  have h3 := hproper.1 (3 : Fin 52)
  have h4 := hproper.1 (4 : Fin 52)
  have h5 := hproper.1 (5 : Fin 52)
  have h6 := hproper.1 (6 : Fin 52)
  have h7 := hproper.1 (7 : Fin 52)
  have h8 := hproper.1 (8 : Fin 52)
  have h9 := hproper.1 (9 : Fin 52)
  have h10 := hproper.1 (10 : Fin 52)
  have h11 := hproper.1 (11 : Fin 52)
  have h12 := hproper.1 (12 : Fin 52)
  have h13 := hproper.1 (13 : Fin 52)
  have h14 := hproper.1 (14 : Fin 52)
  have h15 := hproper.1 (15 : Fin 52)
  have h16 := hproper.1 (16 : Fin 52)
  have h17 := hproper.1 (17 : Fin 52)
  have h18 := hproper.1 (18 : Fin 52)
  have h19 := hproper.1 (19 : Fin 52)
  have h20 := hproper.1 (20 : Fin 52)
  have h21 := hproper.1 (21 : Fin 52)
  have h22 := hproper.1 (22 : Fin 52)
  have h23 := hproper.1 (23 : Fin 52)
  have h24 := hproper.1 (24 : Fin 52)
  have h25 := hproper.1 (25 : Fin 52)
  have h26 := hproper.1 (26 : Fin 52)
  have h27 := hproper.1 (27 : Fin 52)
  have h28 := hproper.1 (28 : Fin 52)
  have h29 := hproper.1 (29 : Fin 52)
  have h30 := hproper.1 (30 : Fin 52)
  have h31 := hproper.1 (31 : Fin 52)
  have h32 := hproper.1 (32 : Fin 52)
  have h33 := hproper.1 (33 : Fin 52)
  have h34 := hproper.1 (34 : Fin 52)
  have h35 := hproper.1 (35 : Fin 52)
  have h36 := hproper.1 (36 : Fin 52)
  have h37 := hproper.1 (37 : Fin 52)
  have h38 := hproper.1 (38 : Fin 52)
  have h39 := hproper.1 (39 : Fin 52)
  have h40 := hproper.1 (40 : Fin 52)
  have h41 := hproper.1 (41 : Fin 52)
  have h42 := hproper.1 (42 : Fin 52)
  have h43 := hproper.1 (43 : Fin 52)
  have h44 := hproper.1 (44 : Fin 52)
  have h45 := hproper.1 (45 : Fin 52)
  have h46 := hproper.1 (46 : Fin 52)
  have h47 := hproper.1 (47 : Fin 52)
  have h48 := hproper.1 (48 : Fin 52)
  have h49 := hproper.1 (49 : Fin 52)
  have h50 := hproper.1 (50 : Fin 52)
  have h51 := hproper.1 (51 : Fin 52)
  simp [twoWayConverterCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51
  funext dart
  fin_cases dart <;>
    simp_all [twoWayConverterFlagColour,
      twoWayConverterVertex, twoWayConverterExtract]

theorem twoWayConverterFlagColour_proper_iff
    (c : Fin 14 → Fin 3) :
    ProperThreeColouring twoWayConverterCode
      (twoWayConverterFlagColour c) ↔ TwoWayConverterEdges c := by
  constructor
  · intro h
    unfold TwoWayConverterEdges
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (0 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (2 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (4 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (6 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (8 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (10 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (12 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (14 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (16 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (18 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (20 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (22 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (24 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (26 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (28 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (30 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (32 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (34 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (36 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (38 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (40 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (42 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (44 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (46 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (48 : Fin 52)).symm
    · simpa [twoWayConverterCode, twoWayConverterFlagColour,
        twoWayConverterVertex] using
        (h.2 (50 : Fin 52)).symm
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
    constructor
    · intro dart
      fin_cases dart <;> rfl
    · intro dart
      fin_cases dart <;>
        simp [twoWayConverterCode, twoWayConverterFlagColour,
          twoWayConverterVertex, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, ne_comm]

/-- All proper flag colourings are exactly the proper fourteen-vertex
colourings, including every private diamond centre. -/
def twoWayConverterColouringEquiv :
    {colour : Fin 52 → Fin 3 //
      ProperThreeColouring twoWayConverterCode colour} ≃
    {vertexColour : Fin 14 → Fin 3 //
      TwoWayConverterEdges vertexColour} where
  toFun colour := ⟨twoWayConverterExtract colour.1, by
    apply (twoWayConverterFlagColour_proper_iff _).mp
    rw [twoWayConverterFlagColour_extract colour.1 colour.2]
    exact colour.2⟩
  invFun vertexColour :=
    ⟨twoWayConverterFlagColour vertexColour.1,
      (twoWayConverterFlagColour_proper_iff _).mpr vertexColour.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact twoWayConverterFlagColour_extract colour.1 colour.2
  right_inv vertexColour := by
    apply Subtype.ext
    exact twoWayConverterExtract_flagColour vertexColour.1

end Undec.Core.Holant.Problem
