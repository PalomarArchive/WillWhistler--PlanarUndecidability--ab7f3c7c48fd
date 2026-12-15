module

public import Undec.Core.Holant.Problem.PlanarThreeColouringSectorClauseKernel
public import Undec.Core.Holant.Problem.PlanarThreeColouringFacePairDuplicatorColour

/-!
# Exact finite component network for a three-sector clause

This is the colour-state composition suggested by Barbanchon, Figure 15:
one physical 24-dart three-pair reference duplicator, three physical
20-dart one-way converter cores, and an internal triangle. The wheel's
three named ordered pairs are actual rim vertices in its certified
outer-face order. The converter and triangle constraints give an exact
factor-one one-in-three fibre.

This component network is **not yet a single plane map**. A physical
sector clause still needs a planar embedding that glues each converter's
reference ports to its wheel pair, exposes one signal in each sector,
and realizes the two triangle guard edges without crossings. The compact
converter core here has no such embedding theorem. No graph-reduction
claim is made from the component count alone.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Every field is a full colouring of an actual numbered finite
component, or the three actual triangle vertex colours. -/
structure SectorClauseComponents where
  wheelColour : Fin 24 → Fin 3
  triangleColour : Fin 3 → Fin 3
  converterColour : Fin 3 → Fin 20 → Fin 3

/-- Precise shared-port and edge constraints of the finite network.
The two guards select the triangle orientation. -/
structure SectorClauseComponents.Valid
    (black gray : Fin 3) (bits : Fin 3 → Bool)
    (state : SectorClauseComponents) : Prop where
  wheelProper : ProperThreeColouring facePairDuplicatorCode
    state.wheelColour
  wheelBlack : state.wheelColour 0 = black
  wheelGray : state.wheelColour 2 = gray
  triangle01 : state.triangleColour 0 ≠ state.triangleColour 1
  triangle12 : state.triangleColour 1 ≠ state.triangleColour 2
  triangle20 : state.triangleColour 2 ≠ state.triangleColour 0
  triangleNotGray : state.triangleColour 0 ≠ gray
  triangleNotBlack : state.triangleColour 2 ≠ black
  converterProper (port : Fin 3) :
    ProperThreeColouring oneWayConverterCoreCode
      (state.converterColour port)
  converterSignal (port : Fin 3) :
    state.converterColour port 0 =
      sectorClauseSignalColour black gray (bits port)
  converterTriangle (port : Fin 3) :
    state.converterColour port 4 = state.triangleColour port
  converterBlack (port : Fin 3) :
    state.converterColour port 8 =
      state.wheelColour (facePairDuplicatorFirstPort port)
  converterGray (port : Fin 3) :
    state.converterColour port 1 =
      state.wheelColour (facePairDuplicatorSecondPort port)

def SectorClauseComponentFibre
    (black gray : Fin 3) (bits : Fin 3 → Bool) :=
  {state : SectorClauseComponents //
    state.Valid black gray bits}

/-- The physical rim vertex in sector `port` carrying the first
reference colour. -/
def SectorClauseComponents.blackOutput
    (state : SectorClauseComponents) (port : Fin 3) : Fin 3 :=
  state.wheelColour (facePairDuplicatorFirstPort port)

/-- The physical rim vertex in sector `port` carrying the second
reference colour. -/
def SectorClauseComponents.grayOutput
    (state : SectorClauseComponents) (port : Fin 3) : Fin 3 :=
  state.wheelColour (facePairDuplicatorSecondPort port)

theorem SectorClauseComponents.Valid.outputs
    {black gray : Fin 3} {bits : Fin 3 → Bool}
    {state : SectorClauseComponents}
    (h : state.Valid black gray bits) (port : Fin 3) :
    state.blackOutput port = black ∧
      state.grayOutput port = gray := by
  obtain ⟨hfirst, hsecond⟩ :=
    facePairDuplicator_ports state.wheelColour h.wheelProper port
  exact ⟨hfirst.trans h.wheelBlack, hsecond.trans h.wheelGray⟩

private theorem componentTriangleValid
    {black gray : Fin 3} {bits : Fin 3 → Bool}
    (state : SectorClauseComponentFibre black gray bits) :
    SectorClauseTriangleValid black gray bits
      state.1.triangleColour := by
  let h := state.2
  refine ⟨h.triangle01, h.triangle12, h.triangle20,
    h.triangleNotGray, h.triangleNotBlack, ?_⟩
  intro port
  have hout := h.outputs port
  let physical : OneWayConverterCorePhysicalFibre
      black gray
      (sectorClauseSignalColour black gray (bits port))
      (state.1.triangleColour port) :=
    ⟨state.1.converterColour port,
      h.converterProper port,
      h.converterSignal port,
      h.converterTriangle port,
      (h.converterBlack port).trans hout.1,
      (h.converterGray port).trans hout.2⟩
  exact oneWayConverterCorePhysical_relation
    black gray
    (sectorClauseSignalColour black gray (bits port))
    (state.1.triangleColour port) physical

private noncomputable def chosenConverter
    (black gray x t : Fin 3)
    (hrel : OneWayConverterCoreRelation black gray x t) :
    OneWayConverterCorePhysicalFibre black gray x t :=
  Classical.choose
    (oneWayConverterCorePhysical_exists_unique
      black gray x t hrel)

private theorem chosenConverter_unique
    (black gray x t : Fin 3)
    (hrel : OneWayConverterCoreRelation black gray x t)
    (other : OneWayConverterCorePhysicalFibre black gray x t) :
    other = chosenConverter black gray x t hrel :=
  Classical.choose_spec
    (oneWayConverterCorePhysical_exists_unique
      black gray x t hrel) other

private theorem triangle_relation
    {black gray : Fin 3} {bits : Fin 3 → Bool}
    (triangle : SectorClauseTriangleFibre black gray bits)
    (port : Fin 3) :
    OneWayConverterCoreRelation black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) :=
  triangle.2.2.2.2.2.2 port

/-- Construct the unique component state from one surviving triangle.
The three full converter flag colourings are selected using their
checked physical one-point fibres. -/
private noncomputable def componentsOfTriangle
    {black gray : Fin 3} {bits : Fin 3 → Bool}
    (triangle : SectorClauseTriangleFibre black gray bits) :
    SectorClauseComponentFibre black gray bits := by
  let hrel (port : Fin 3) := triangle_relation triangle port
  have hbg : black ≠ gray := (hrel 0).1
  let wheel := facePairDuplicatorColour black gray
  let converters (port : Fin 3) : Fin 20 → Fin 3 :=
    (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).1
  refine ⟨⟨wheel, triangle.1, converters⟩, ?_⟩
  refine {
    wheelProper := facePairDuplicatorColour_proper black gray hbg
    wheelBlack := by rfl
    wheelGray := by rfl
    triangle01 := triangle.2.1
    triangle12 := triangle.2.2.1
    triangle20 := triangle.2.2.2.1
    triangleNotGray := triangle.2.2.2.2.1
    triangleNotBlack := triangle.2.2.2.2.2.1
    converterProper := ?_
    converterSignal := ?_
    converterTriangle := ?_
    converterBlack := ?_
    converterGray := ?_
  }
  · intro port
    exact (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).2.1
  · intro port
    exact (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).2.2.1
  · intro port
    exact (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).2.2.2.1
  · intro port
    have hpair :=
      (facePairDuplicator_ports wheel
        (facePairDuplicatorColour_proper black gray hbg) port).1
    have hchosen := (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).2.2.2.2.1
    exact hchosen.trans (hpair.trans (by rfl)).symm
  · intro port
    have hpair :=
      (facePairDuplicator_ports wheel
        (facePairDuplicatorColour_proper black gray hbg) port).2
    have hchosen := (chosenConverter black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle.1 port) (hrel port)).2.2.2.2.2
    exact hchosen.trans (hpair.trans (by rfl)).symm

private theorem components_ext
    {first second : SectorClauseComponents}
    (hwheel : first.wheelColour = second.wheelColour)
    (htriangle : first.triangleColour = second.triangleColour)
    (hconverter : first.converterColour = second.converterColour) :
    first = second := by
  cases first
  cases second
  cases hwheel
  cases htriangle
  cases hconverter
  rfl

/-- The complete component network has no state beyond its triangle:
the physical wheel and all three physical converter colourings are
forced. -/
@[no_expose]
noncomputable def sectorClauseComponentTriangleEquiv
    (black gray : Fin 3) (bits : Fin 3 → Bool) :
    SectorClauseComponentFibre black gray bits ≃
      SectorClauseTriangleFibre black gray bits where
  toFun state := ⟨state.1.triangleColour,
    componentTriangleValid state⟩
  invFun triangle := componentsOfTriangle triangle
  left_inv state := by
    apply Subtype.ext
    apply components_ext
    · have hw := facePairDuplicatorColour_unique
        state.1.wheelColour state.2.wheelProper
      rw [state.2.wheelBlack, state.2.wheelGray] at hw
      exact hw.symm
    · rfl
    · funext port
      let triangle : SectorClauseTriangleFibre black gray bits :=
        ⟨state.1.triangleColour, componentTriangleValid state⟩
      have hout := state.2.outputs port
      let current : OneWayConverterCorePhysicalFibre
          black gray
          (sectorClauseSignalColour black gray (bits port))
          (state.1.triangleColour port) :=
        ⟨state.1.converterColour port,
          state.2.converterProper port,
          state.2.converterSignal port,
          state.2.converterTriangle port,
          (state.2.converterBlack port).trans hout.1,
          (state.2.converterGray port).trans hout.2⟩
      have hunique := chosenConverter_unique black gray
        (sectorClauseSignalColour black gray (bits port))
        (state.1.triangleColour port)
        (triangle_relation triangle port) current
      exact (congrArg Subtype.val hunique).symm
  right_inv triangle := by
    apply Subtype.ext
    rfl

/-- Barbanchon's local factor-one law for this fully coloured finite
component network. The exact multiplier is one for a satisfying
one-in-three clause and zero otherwise, with the ordered frame fixed.
The outer-sector embedding of these components remains a separate
geometric obligation. -/
theorem sectorClauseComponentFibre_card
    (black gray : Fin 3) (bits : Fin 3 → Bool) :
    Nat.card (SectorClauseComponentFibre black gray bits) =
      if black ≠ gray ∧ OneInThree (bits 0) (bits 1) (bits 2)
      then 1 else 0 := by
  rw [Nat.card_congr
    (sectorClauseComponentTriangleEquiv black gray bits)]
  simpa only [Nat.card_eq_fintype_card] using
    sectorClauseTriangleFibre_card black gray bits

end Undec.Core.Holant.Problem
