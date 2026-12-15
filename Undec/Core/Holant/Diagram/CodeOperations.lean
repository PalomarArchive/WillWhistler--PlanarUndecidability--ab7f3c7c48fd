module

public import Undec.Core.Holant.Diagram.Code
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonical operations on dependent shape codes

This module implements the typed numeric counterpart of semantic disjoint
union.  The first shape occupies each initial `Fin` segment and the second
shape occupies the following segment.  Establishing the operation at this
dependent layer is the bridge needed to prove that raw table operations parse
to the intended semantic diagram operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Arity table obtained by concatenating the two vertex segments. -/
@[reducible]
def unionArity (first second : ShapeCode) :
    Fin (first.vertexCount + second.vertexCount) → ℕ :=
  Fin.addCases first.arity second.arity

/-- View a port of a first-segment vertex at its original arity. -/
@[reducible]
def leftPort
    (first second : ShapeCode) (vertex : Fin first.vertexCount)
    (port :
      Fin
        (unionArity first second
          (Fin.castAdd second.vertexCount vertex))) :
    Fin (first.arity vertex) :=
  Fin.cast (by simp [unionArity]) port

/-- View a port of a following-segment vertex at its original arity. -/
@[reducible]
def rightPort
    (first second : ShapeCode) (vertex : Fin second.vertexCount)
    (port :
      Fin
        (unionArity first second
          (Fin.natAdd first.vertexCount vertex))) :
    Fin (second.arity vertex) :=
  Fin.cast (by simp [unionArity]) port

/-- Include an original first-segment port into the union arity. -/
@[reducible]
def leftPortIn
    (first second : ShapeCode) (vertex : Fin first.vertexCount)
    (port : Fin (first.arity vertex)) :
    Fin
      (unionArity first second
        (Fin.castAdd second.vertexCount vertex)) :=
  Fin.cast (by simp [unionArity]) port

/-- Include an original following-segment port into the union arity. -/
@[reducible]
def rightPortIn
    (first second : ShapeCode) (vertex : Fin second.vertexCount)
    (port : Fin (second.arity vertex)) :
    Fin
      (unionArity first second
        (Fin.natAdd first.vertexCount vertex)) :=
  Fin.cast (by simp [unionArity]) port

/-- Canonical disjoint union of two dependent finite shape codes. -/
@[reducible]
def disjointUnion (first second : ShapeCode) : ShapeCode where
  flagCount := first.flagCount + second.flagCount
  vertexCount := first.vertexCount + second.vertexCount
  boundaryCount := first.boundaryCount + second.boundaryCount
  attach :=
    Fin.addCases
      (fun flag =>
        (first.attach flag).map
          (Fin.castAdd second.vertexCount)
          (Fin.castAdd second.boundaryCount))
      (fun flag =>
        (second.attach flag).map
          (Fin.natAdd first.vertexCount)
          (Fin.natAdd first.boundaryCount))
  pairing :=
    Fin.addCases
      (fun flag =>
        Fin.castAdd second.flagCount (first.pairing flag))
      (fun flag =>
        Fin.natAdd first.flagCount (second.pairing flag))
  arity := unionArity first second
  portFlag :=
    Fin.addCases
      (fun vertex port =>
        Fin.castAdd second.flagCount
          (first.portFlag vertex
            (leftPort first second vertex port)))
      (fun vertex port =>
        Fin.natAdd first.flagCount
          (second.portFlag vertex
            (rightPort first second vertex port)))
  boundaryFlag :=
    Fin.addCases
      (fun boundary =>
        Fin.castAdd second.flagCount
          (first.boundaryFlag boundary))
      (fun boundary =>
        Fin.natAdd first.flagCount
          (second.boundaryFlag boundary))
  circles := first.circles + second.circles

@[simp]
theorem disjointUnion_flagCount
    (first second : ShapeCode) :
    (first.disjointUnion second).flagCount =
      first.flagCount + second.flagCount :=
  rfl

@[simp]
theorem disjointUnion_vertexCount
    (first second : ShapeCode) :
    (first.disjointUnion second).vertexCount =
      first.vertexCount + second.vertexCount :=
  rfl

@[simp]
theorem disjointUnion_boundaryCount
    (first second : ShapeCode) :
    (first.disjointUnion second).boundaryCount =
      first.boundaryCount + second.boundaryCount :=
  rfl

@[simp]
theorem disjointUnion_circles
    (first second : ShapeCode) :
    (first.disjointUnion second).circles =
      first.circles + second.circles :=
  rfl

/-- Juxtaposition has exactly the sum of the two port-table lengths. -/
@[simp]
theorem disjointUnion_portCount
    (first second : ShapeCode) :
    (first.disjointUnion second).portCount =
      first.portCount + second.portCount := by
  simp [portCount, disjointUnion, unionArity, Fin.sum_univ_add]

/-- The coarse table-item count is additive under juxtaposition. -/
@[simp]
theorem disjointUnion_itemCount
    (first second : ShapeCode) :
    (first.disjointUnion second).itemCount =
      first.itemCount + second.itemCount := by
  simp [itemCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The union arity on an initial-segment vertex is its original arity. -/
@[simp]
theorem disjointUnion_arity_castAdd
    (first second : ShapeCode)
    (vertex : Fin first.vertexCount) :
    (first.disjointUnion second).arity
        (Fin.castAdd second.vertexCount vertex) =
      first.arity vertex := by
  simp [unionArity]

/-- The union arity on a following-segment vertex is its original arity. -/
@[simp]
theorem disjointUnion_arity_natAdd
    (first second : ShapeCode)
    (vertex : Fin second.vertexCount) :
    (first.disjointUnion second).arity
        (Fin.natAdd first.vertexCount vertex) =
      second.arity vertex := by
  simp [unionArity]

/-- Attachment lookup on the initial flag segment. -/
@[simp]
theorem disjointUnion_attach_castAdd
    (first second : ShapeCode)
    (flag : Fin first.flagCount) :
    (first.disjointUnion second).attach
        (Fin.castAdd second.flagCount flag) =
      (first.attach flag).map
        (Fin.castAdd second.vertexCount)
        (Fin.castAdd second.boundaryCount) := by
  simp [disjointUnion]

/-- Attachment lookup on the following flag segment. -/
@[simp]
theorem disjointUnion_attach_natAdd
    (first second : ShapeCode)
    (flag : Fin second.flagCount) :
    (first.disjointUnion second).attach
        (Fin.natAdd first.flagCount flag) =
      (second.attach flag).map
        (Fin.natAdd first.vertexCount)
        (Fin.natAdd first.boundaryCount) := by
  simp [disjointUnion]

/-- Pairing lookup on the initial flag segment. -/
@[simp]
theorem disjointUnion_pairing_castAdd
    (first second : ShapeCode)
    (flag : Fin first.flagCount) :
    (first.disjointUnion second).pairing
        (Fin.castAdd second.flagCount flag) =
      Fin.castAdd second.flagCount
        (first.pairing flag) := by
  simp [disjointUnion]

/-- Pairing lookup on the following flag segment. -/
@[simp]
theorem disjointUnion_pairing_natAdd
    (first second : ShapeCode)
    (flag : Fin second.flagCount) :
    (first.disjointUnion second).pairing
        (Fin.natAdd first.flagCount flag) =
      Fin.natAdd first.flagCount
        (second.pairing flag) := by
  simp [disjointUnion]

/-- Boundary-flag lookup on the initial boundary segment. -/
@[simp]
theorem disjointUnion_boundaryFlag_castAdd
    (first second : ShapeCode)
    (boundary : Fin first.boundaryCount) :
    (first.disjointUnion second).boundaryFlag
        (Fin.castAdd second.boundaryCount boundary) =
      Fin.castAdd second.flagCount
        (first.boundaryFlag boundary) := by
  simp [disjointUnion]

/-- Boundary-flag lookup on the following boundary segment. -/
@[simp]
theorem disjointUnion_boundaryFlag_natAdd
    (first second : ShapeCode)
    (boundary : Fin second.boundaryCount) :
    (first.disjointUnion second).boundaryFlag
        (Fin.natAdd first.boundaryCount boundary) =
      Fin.natAdd first.flagCount
        (second.boundaryFlag boundary) := by
  simp [disjointUnion]

/-- Port-flag lookup on an initial-segment vertex. -/
theorem disjointUnion_portFlag_castAdd
    (first second : ShapeCode)
    (vertex : Fin first.vertexCount)
    (port :
      Fin
        ((first.disjointUnion second).arity
          (Fin.castAdd second.vertexCount vertex))) :
    (first.disjointUnion second).portFlag
        (Fin.castAdd second.vertexCount vertex) port =
      Fin.castAdd second.flagCount
        (first.portFlag vertex
          (Fin.cast
            (disjointUnion_arity_castAdd first second vertex)
            port)) := by
  simp only [disjointUnion, Fin.addCases_left]

/-- Port-flag lookup on a following-segment vertex. -/
theorem disjointUnion_portFlag_natAdd
    (first second : ShapeCode)
    (vertex : Fin second.vertexCount)
    (port :
      Fin
        ((first.disjointUnion second).arity
          (Fin.natAdd first.vertexCount vertex))) :
    (first.disjointUnion second).portFlag
        (Fin.natAdd first.vertexCount vertex) port =
      Fin.natAdd first.flagCount
        (second.portFlag vertex
          (Fin.cast
            (disjointUnion_arity_natAdd first second vertex)
            port)) := by
  simp only [disjointUnion, Fin.addCases_right]

/-- Serialising a port row belonging to the first summand leaves all flag
indices unchanged. -/
theorem disjointUnion_portFlag_left_row
    (first second : ShapeCode)
    (vertex : Fin first.vertexCount) :
    (List.ofFn
        ((first.disjointUnion second).portFlag
          (Fin.castAdd second.vertexCount vertex))).map Fin.val =
      (List.ofFn (first.portFlag vertex)).map Fin.val := by
  simp [disjointUnion, leftPort, unionArity,
    List.map_ofFn, Function.comp_def]

/-- Serialising a port row belonging to the second summand shifts every
flag index by the size of the first flag segment. -/
theorem disjointUnion_portFlag_right_row
    (first second : ShapeCode)
    (vertex : Fin second.vertexCount) :
    (List.ofFn
        ((first.disjointUnion second).portFlag
          (Fin.natAdd first.vertexCount vertex))).map Fin.val =
      ((List.ofFn (second.portFlag vertex)).map Fin.val).map
        (· + first.flagCount) := by
  simp [disjointUnion, rightPort, unionArity,
    List.map_ofFn, Function.comp_def]
  funext port
  omega

/-- Canonical disjoint union preserves all dependent shape invariants. -/
theorem disjointUnion_wellFormed
    {first second : ShapeCode}
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    (first.disjointUnion second).WellFormed := by
  constructor
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro oldFlag
      simpa only [disjointUnion, Fin.addCases_left] using
        congrArg (Fin.castAdd second.flagCount)
          (hfirst.pairing_involutive oldFlag)
    · intro oldFlag
      simpa only [disjointUnion, Fin.addCases_right] using
        congrArg (Fin.natAdd first.flagCount)
          (hsecond.pairing_involutive oldFlag)
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro oldFlag equality
      simp only [disjointUnion, Fin.addCases_left] at equality
      apply hfirst.pairing_fixedPointFree oldFlag
      exact Fin.castAdd_injective _ _ equality
    · intro oldFlag equality
      simp only [disjointUnion, Fin.addCases_right] at equality
      apply hsecond.pairing_fixedPointFree oldFlag
      exact Fin.natAdd_injective _ _ equality
  · intro vertex
    refine Fin.addCases ?_ ?_ vertex
    · intro oldVertex port
      simp only [disjointUnion, Fin.addCases_left]
      rw [hfirst.attach_portFlag]
      rfl
    · intro oldVertex port
      simp only [disjointUnion, Fin.addCases_right]
      rw [hsecond.attach_portFlag]
      rfl
  · intro vertex
    refine Fin.addCases ?_ ?_ vertex
    · intro oldVertex firstPort secondPort equality
      simp only [disjointUnion, Fin.addCases_left] at equality
      have hflags :
          first.portFlag oldVertex
              (leftPort first second oldVertex firstPort) =
            first.portFlag oldVertex
              (leftPort first second oldVertex secondPort) := by
        exact Fin.castAdd_injective _ _ equality
      have hports :=
        hfirst.portFlag_injective oldVertex hflags
      apply Fin.ext
      have hvalues := congrArg Fin.val hports
      change firstPort.val = secondPort.val at hvalues
      exact hvalues
    · intro oldVertex firstPort secondPort equality
      simp only [disjointUnion, Fin.addCases_right] at equality
      have hflags :
          second.portFlag oldVertex
              (rightPort first second oldVertex firstPort) =
            second.portFlag oldVertex
              (rightPort first second oldVertex secondPort) := by
        exact Fin.natAdd_injective _ _ equality
      have hports :=
        hsecond.portFlag_injective oldVertex hflags
      apply Fin.ext
      have hvalues := congrArg Fin.val hports
      change firstPort.val = secondPort.val at hvalues
      exact hvalues
  · intro vertex
    refine Fin.addCases ?_ ?_ vertex
    · intro oldVertex flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        have hold :
            first.attach oldFlag = Sum.inl oldVertex := by
          rcases hfirstAttach : first.attach oldFlag with
            firstVertex | firstBoundary
          · have hvertices :
                Fin.castAdd second.vertexCount firstVertex =
                  Fin.castAdd second.vertexCount oldVertex := by
              simpa [disjointUnion, hfirstAttach] using
                hattach
            have := Fin.castAdd_injective _ _ hvertices
            exact congrArg Sum.inl this
          · simp [disjointUnion, hfirstAttach] at hattach
        obtain ⟨port, hport⟩ :=
          hfirst.portFlag_complete oldVertex oldFlag hold
        refine
          ⟨leftPortIn first second oldVertex port, ?_⟩
        simp only [disjointUnion, Fin.addCases_left]
        have hleftPort :
            leftPort first second oldVertex
                (leftPortIn first second oldVertex port) =
              port := by
          apply Fin.ext
          rfl
        rw [hleftPort, hport]
      · intro oldFlag hattach
        exfalso
        rcases hsecondAttach : second.attach oldFlag with
          secondVertex | secondBoundary
        · have hvertices :
              Fin.natAdd first.vertexCount secondVertex =
                Fin.castAdd second.vertexCount oldVertex := by
            simpa [disjointUnion, hsecondAttach] using hattach
          have hvalues := congrArg Fin.val hvertices
          simp at hvalues
          omega
        · simp [disjointUnion, hsecondAttach] at hattach
    · intro oldVertex flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        exfalso
        rcases hfirstAttach : first.attach oldFlag with
          firstVertex | firstBoundary
        · have hvertices :
              Fin.castAdd second.vertexCount firstVertex =
                Fin.natAdd first.vertexCount oldVertex := by
            simpa [disjointUnion, hfirstAttach] using hattach
          have hvalues := congrArg Fin.val hvertices
          simp at hvalues
          omega
        · simp [disjointUnion, hfirstAttach] at hattach
      · intro oldFlag hattach
        have hold :
            second.attach oldFlag = Sum.inl oldVertex := by
          rcases hsecondAttach : second.attach oldFlag with
            secondVertex | secondBoundary
          · have hvertices :
                Fin.natAdd first.vertexCount secondVertex =
                  Fin.natAdd first.vertexCount oldVertex := by
              simpa [disjointUnion, hsecondAttach] using
                hattach
            have := Fin.natAdd_injective _ _ hvertices
            exact congrArg Sum.inl this
          · simp [disjointUnion, hsecondAttach] at hattach
        obtain ⟨port, hport⟩ :=
          hsecond.portFlag_complete oldVertex oldFlag hold
        refine
          ⟨rightPortIn first second oldVertex port, ?_⟩
        simp only [disjointUnion, Fin.addCases_right]
        have hrightPort :
            rightPort first second oldVertex
                (rightPortIn first second oldVertex port) =
              port := by
          apply Fin.ext
          rfl
        rw [hrightPort, hport]
  · intro boundary
    refine Fin.addCases ?_ ?_ boundary
    · intro oldBoundary
      simp [disjointUnion,
        hfirst.attach_boundaryFlag oldBoundary]
    · intro oldBoundary
      simp [disjointUnion,
        hsecond.attach_boundaryFlag oldBoundary]
  · intro boundary
    refine Fin.addCases ?_ ?_ boundary
    · intro oldBoundary flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        have hold :
            first.attach oldFlag = Sum.inr oldBoundary := by
          rcases hfirstAttach : first.attach oldFlag with
            firstVertex | firstBoundary
          · simp [disjointUnion, hfirstAttach] at hattach
          · have hboundaries :
                Fin.castAdd second.boundaryCount firstBoundary =
                  Fin.castAdd second.boundaryCount oldBoundary := by
              simpa [disjointUnion, hfirstAttach] using
                hattach
            have := Fin.castAdd_injective _ _ hboundaries
            exact congrArg Sum.inr this
        simp only [disjointUnion, Fin.addCases_left]
        change
          Fin.castAdd second.flagCount oldFlag =
            Fin.castAdd second.flagCount
              (first.boundaryFlag oldBoundary)
        exact congrArg (Fin.castAdd second.flagCount)
          (hfirst.boundaryFlag_complete
            oldBoundary oldFlag hold)
      · intro oldFlag hattach
        exfalso
        rcases hsecondAttach : second.attach oldFlag with
          secondVertex | secondBoundary
        · simp [disjointUnion, hsecondAttach] at hattach
        · have hboundaries :
              Fin.natAdd first.boundaryCount secondBoundary =
                Fin.castAdd second.boundaryCount oldBoundary := by
            simpa [disjointUnion, hsecondAttach] using hattach
          have hvalues := congrArg Fin.val hboundaries
          simp at hvalues
          omega
    · intro oldBoundary flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        exfalso
        rcases hfirstAttach : first.attach oldFlag with
          firstVertex | firstBoundary
        · simp [disjointUnion, hfirstAttach] at hattach
        · have hboundaries :
              Fin.castAdd second.boundaryCount firstBoundary =
                Fin.natAdd first.boundaryCount oldBoundary := by
            simpa [disjointUnion, hfirstAttach] using hattach
          have hvalues := congrArg Fin.val hboundaries
          simp at hvalues
          omega
      · intro oldFlag hattach
        have hold :
            second.attach oldFlag = Sum.inr oldBoundary := by
          rcases hsecondAttach : second.attach oldFlag with
            secondVertex | secondBoundary
          · simp [disjointUnion, hsecondAttach] at hattach
          · have hboundaries :
                Fin.natAdd first.boundaryCount secondBoundary =
                  Fin.natAdd first.boundaryCount oldBoundary := by
              simpa [disjointUnion, hsecondAttach] using
                hattach
            have := Fin.natAdd_injective _ _ hboundaries
            exact congrArg Sum.inr this
        simp only [disjointUnion, Fin.addCases_right]
        change
          Fin.natAdd first.flagCount oldFlag =
            Fin.natAdd first.flagCount
              (second.boundaryFlag oldBoundary)
        exact congrArg (Fin.natAdd first.flagCount)
          (hsecond.boundaryFlag_complete
            oldBoundary oldFlag hold)

end Undec.Core.Holant.Diagram.ShapeCode
