module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenPathClassComplete
public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedTilePorts
public import Undec.Core.Holant.Source.FiniteRelationSurjectiveQuotient

/-!
# Gluing selected radial paths at source rotation vertices

The source rotation joins boundary ports of distinct or repeated
edge tiles. The local path theorem contracts each tile's selected
red/blue graph to its prescribed port matching. This file compares
the generated component quotients before and after that contraction.
It does not identify the abstract slot graph with the public
red-subdivided edge-occurrence graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

abbrev RadialChosenGlobalSlot (code : MapCode) (k : ℕ) :=
  RadialEdgeRepresentative code × RadialTileSlot k

abbrev RadialChosenGlobalPort (code : MapCode) (k : ℕ) :=
  RadialEdgeRepresentative code × RadialBoundaryPort k

def radialChosenGlobalPortEmbed
    (code : MapCode) (k : ℕ) (hk : 0 < k) :
    RadialChosenGlobalPort code k → RadialChosenGlobalSlot code k
  | (tile, port) => (tile, radialBoundaryPortSlot hk port)

def radialChosenGlobalLocalMate
    (code : MapCode) (k : ℕ)
    (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    RadialChosenGlobalPort code k :=
  (port.1,
    (radialK1PortSideMate (phase port.1) port.2.1, port.2.2))

/-- A local selected path or a physical source-rotation port join. -/
def radialChosenGlobalPortStep
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalPort code k) : Prop :=
  second = radialChosenGlobalLocalMate code k phase first ∨
    second = radialIndexedTilePortPairing code hwell k first

/-- One selected red/blue tile edge or one joined source-rotation
boundary pair, on the unsuppressed tile-slot carrier. -/
def radialChosenGlobalSlotStep
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalSlot code k) : Prop :=
  (first.1 = second.1 ∧
    radialTileChosenAdj k hk (phase first.1) first.2 second.2) ∨
  ∃ port : RadialChosenGlobalPort code k,
    first = radialChosenGlobalPortEmbed code k hk port ∧
    second = radialChosenGlobalPortEmbed code k hk
      (radialIndexedTilePortPairing code hwell k port)

/-- Choose a boundary port in the same local selected path. For an
actual boundary slot, choose that very port. -/
noncomputable def radialChosenLocalPortProjection
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) : RadialBoundaryPort k := by
  classical
  by_cases hboundary : ∃ port : RadialBoundaryPort k,
      slot = radialBoundaryPortSlot hk port
  · exact Classical.choose hboundary
  · exact Classical.choose
      (radialTileChosen_reaches_boundary k hk vertical slot)

theorem radialChosenLocalPortProjection_boundary
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (port : RadialBoundaryPort k) :
    radialChosenLocalPortProjection k hk vertical
      (radialBoundaryPortSlot hk port) = port := by
  classical
  unfold radialChosenLocalPortProjection
  split_ifs with hboundary
  · exact (radialBoundaryPortSlot_injective hk)
      (Classical.choose_spec hboundary).symm
  · exact False.elim (hboundary ⟨port, rfl⟩)

theorem radialChosenLocalPortProjection_connected
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenConnected k hk vertical slot
      (radialBoundaryPortSlot hk
        (radialChosenLocalPortProjection k hk vertical slot)) := by
  classical
  unfold radialChosenLocalPortProjection
  split_ifs with hboundary
  · exact Eq.mp
      (congrArg
        (fun target => radialTileChosenConnected k hk vertical slot target)
        (Classical.choose_spec hboundary))
      (Relation.EqvGen.refl slot)
  · exact (Classical.choose_spec
      (radialTileChosen_reaches_boundary k hk vertical slot))

noncomputable def radialChosenGlobalPortProjection
    (code : MapCode) (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool) :
    RadialChosenGlobalSlot code k → RadialChosenGlobalPort code k
  | (tile, slot) =>
    (tile, radialChosenLocalPortProjection k hk (phase tile) slot)

theorem radialChosenGlobalPortProjection_embed
    (code : MapCode) (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    radialChosenGlobalPortProjection code k hk phase
      (radialChosenGlobalPortEmbed code k hk port) = port := by
  rcases port with ⟨tile, port⟩
  simp [radialChosenGlobalPortProjection,
    radialChosenGlobalPortEmbed,
    radialChosenLocalPortProjection_boundary]

theorem radialChosenGlobalPortProjection_surjective
    (code : MapCode) (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool) :
    Function.Surjective
      (radialChosenGlobalPortProjection code k hk phase) := by
  intro port
  exact ⟨radialChosenGlobalPortEmbed code k hk port,
    radialChosenGlobalPortProjection_embed code k hk phase port⟩

theorem radialChosenGlobalSlot_localConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : RadialEdgeRepresentative code)
    (first second : RadialTileSlot k)
    (hlocal : radialTileChosenConnected k hk (phase tile) first second) :
    Relation.EqvGen
      (radialChosenGlobalSlotStep code hwell k hk phase)
      (tile, first) (tile, second) := by
  exact Permutation.eqvGen_map_of_rel
    (fun slot : RadialTileSlot k => (tile, slot))
    (fun first second hstep =>
      Relation.EqvGen.rel _ _
        (Or.inl ⟨rfl, hstep⟩)) hlocal

theorem radialChosenGlobalSlot_to_port
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (slot : RadialChosenGlobalSlot code k) :
    Relation.EqvGen
      (radialChosenGlobalSlotStep code hwell k hk phase)
      slot
      (radialChosenGlobalPortEmbed code k hk
        (radialChosenGlobalPortProjection code k hk phase slot)) := by
  rcases slot with ⟨tile, point⟩
  exact radialChosenGlobalSlot_localConnected
    code hwell k hk phase tile point
      (radialBoundaryPortSlot hk
        (radialChosenLocalPortProjection k hk (phase tile) point))
      (radialChosenLocalPortProjection_connected k hk (phase tile) point)

theorem radialChosenGlobalPort_localMateConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    Relation.EqvGen
      (radialChosenGlobalPortStep code hwell k phase)
      port (radialChosenGlobalLocalMate code k phase port) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem radialChosenGlobalPort_externalConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    Relation.EqvGen
      (radialChosenGlobalPortStep code hwell k phase)
      port (radialIndexedTilePortPairing code hwell k port) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem radialChosenGlobalSlot_externalConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    Relation.EqvGen
      (radialChosenGlobalSlotStep code hwell k hk phase)
      (radialChosenGlobalPortEmbed code k hk port)
      (radialChosenGlobalPortEmbed code k hk
        (radialIndexedTilePortPairing code hwell k port)) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨port, rfl, rfl⟩)

theorem radialChosenGlobalSlot_localMateConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (port : RadialChosenGlobalPort code k) :
    Relation.EqvGen
      (radialChosenGlobalSlotStep code hwell k hk phase)
      (radialChosenGlobalPortEmbed code k hk port)
      (radialChosenGlobalPortEmbed code k hk
        (radialChosenGlobalLocalMate code k phase port)) := by
  rcases port with ⟨tile, localPort⟩
  exact radialChosenGlobalSlot_localConnected
    code hwell k hk phase tile _ _
      (radialTileBoundaryMate_connected k hk (phase tile) localPort)

private theorem radialChosenGlobalPort_localConnected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (tile : RadialEdgeRepresentative code)
    (first second : RadialBoundaryPort k)
    (hlocal : radialTileChosenConnected k hk (phase tile)
      (radialBoundaryPortSlot hk first)
      (radialBoundaryPortSlot hk second)) :
    Relation.EqvGen
      (radialChosenGlobalPortStep code hwell k phase)
      (tile, first) (tile, second) := by
  rcases (radialTileChosenBoundaryConnected_iff
    k hk (phase tile) first second).mp hlocal with hsame | hmate
  · subst second
    exact Relation.EqvGen.refl _
  · subst second
    exact radialChosenGlobalPort_localMateConnected
      code hwell k phase (tile, first)

private theorem radialChosenGlobalProjection_step_forward
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalSlot code k)
    (hstep : radialChosenGlobalSlotStep code hwell k hk phase
      first second) :
    Relation.EqvGen
      (radialChosenGlobalPortStep code hwell k phase)
      (radialChosenGlobalPortProjection code k hk phase first)
      (radialChosenGlobalPortProjection code k hk phase second) := by
  rcases hstep with ⟨htile, hlocal⟩ | ⟨port, rfl, rfl⟩
  · rcases first with ⟨tile, firstSlot⟩
    rcases second with ⟨secondTile, secondSlot⟩
    dsimp at htile
    subst secondTile
    let firstPort :=
      radialChosenLocalPortProjection k hk (phase tile) firstSlot
    let secondPort :=
      radialChosenLocalPortProjection k hk (phase tile) secondSlot
    have hfirst := radialChosenLocalPortProjection_connected
      k hk (phase tile) firstSlot
    have hsecond := radialChosenLocalPortProjection_connected
      k hk (phase tile) secondSlot
    have hmiddle : radialTileChosenConnected k hk (phase tile)
        firstSlot secondSlot := Relation.EqvGen.rel _ _ hlocal
    have hports : radialTileChosenConnected k hk (phase tile)
        (radialBoundaryPortSlot hk firstPort)
        (radialBoundaryPortSlot hk secondPort) :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ hfirst)
        (Relation.EqvGen.trans _ _ _ hmiddle hsecond)
    exact radialChosenGlobalPort_localConnected
      code hwell k hk phase tile firstPort secondPort hports
  · rw [radialChosenGlobalPortProjection_embed,
      radialChosenGlobalPortProjection_embed]
    exact radialChosenGlobalPort_externalConnected
      code hwell k phase port

private theorem radialChosenGlobalProjection_step_backward
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalPort code k)
    (hstep : radialChosenGlobalPortStep code hwell k phase
      first second) :
    ∃ firstSlot secondSlot : RadialChosenGlobalSlot code k,
      radialChosenGlobalPortProjection code k hk phase firstSlot = first ∧
      radialChosenGlobalPortProjection code k hk phase secondSlot = second ∧
      Relation.EqvGen
        (radialChosenGlobalSlotStep code hwell k hk phase)
        firstSlot secondSlot := by
  rcases hstep with hmate | hexternal
  · subst second
    refine ⟨radialChosenGlobalPortEmbed code k hk first,
      radialChosenGlobalPortEmbed code k hk
        (radialChosenGlobalLocalMate code k phase first), ?_, ?_, ?_⟩
    · exact radialChosenGlobalPortProjection_embed code k hk phase first
    · exact radialChosenGlobalPortProjection_embed code k hk phase _
    · exact radialChosenGlobalSlot_localMateConnected
        code hwell k hk phase first
  · subst second
    refine ⟨radialChosenGlobalPortEmbed code k hk first,
      radialChosenGlobalPortEmbed code k hk
        (radialIndexedTilePortPairing code hwell k first), ?_, ?_, ?_⟩
    · exact radialChosenGlobalPortProjection_embed code k hk phase first
    · exact radialChosenGlobalPortProjection_embed code k hk phase _
    · exact radialChosenGlobalSlot_externalConnected
        code hwell k hk phase first

private theorem radialChosenGlobalProjection_fibre_connected
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool)
    (first second : RadialChosenGlobalSlot code k)
    (hsame : radialChosenGlobalPortProjection code k hk phase first =
      radialChosenGlobalPortProjection code k hk phase second) :
    Relation.EqvGen
      (radialChosenGlobalSlotStep code hwell k hk phase)
      first second := by
  have hfirst := radialChosenGlobalSlot_to_port
    code hwell k hk phase first
  have hsecond := radialChosenGlobalSlot_to_port
    code hwell k hk phase second
  rw [← hsame] at hsecond
  exact Relation.EqvGen.trans _ _ _ hfirst
    (Relation.EqvGen.symm _ _ hsecond)

/-- Contracting every selected local tile path to its boundary pair
preserves the component quotient after all source rotation joins. -/
@[no_expose]
noncomputable def radialChosenGlobalComponentEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool) :
    FiniteRelation.ClosureQuotient
      (radialChosenGlobalSlotStep code hwell k hk phase) ≃
    FiniteRelation.ClosureQuotient
      (radialChosenGlobalPortStep code hwell k phase) :=
  FiniteRelation.closureQuotientEquivOfSurjective
    (radialChosenGlobalSlotStep code hwell k hk phase)
    (radialChosenGlobalPortStep code hwell k phase)
    (radialChosenGlobalPortProjection code k hk phase)
    (radialChosenGlobalPortProjection_surjective code k hk phase)
    (radialChosenGlobalProjection_step_forward code hwell k hk phase)
    (radialChosenGlobalProjection_step_backward code hwell k hk phase)
    (radialChosenGlobalProjection_fibre_connected code hwell k hk phase)

theorem radialChosenGlobalComponentCount_eq_port
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (phase : RadialEdgeRepresentative code → Bool) :
    Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenGlobalSlotStep code hwell k hk phase)) =
    Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenGlobalPortStep code hwell k phase)) :=
  Nat.card_congr (radialChosenGlobalComponentEquiv
    code hwell k hk phase)

end Undec.Core.Holant.Problem
