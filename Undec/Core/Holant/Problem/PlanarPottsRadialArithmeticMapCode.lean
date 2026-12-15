module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryProofMapOrder
public import Undec.Core.Holant.Source.MapIsomorphismComponents
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram

/-!
# Arithmetic numbered full radial tile

The vertex labels and darts have explicit finite product and sum
numberings. A finite search over that numbering inverts the checked
slot classifier, yielding a computable blue successor and pairing.
The resulting numeric map is isomorphic to the typed full tile. Its
rotation and pairing tables use the official planar-Potts word layout.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Number of internal red split sites in the arithmetic layout. -/
abbrev RadialRedSiteDartCount (k : ℕ) := (k - 1) * k + k * (k - 1)
/-- Number of blue-cycle vertices in the arithmetic layout. -/
abbrev RadialVertexDartCount (k : ℕ) := 4 * k + RadialRedSiteDartCount k * 2
/-- Number of full-tile darts in the arithmetic layout. -/
abbrev RadialTileDartCount (k : ℕ) := RadialVertexDartCount k * 3 + 4 * k

/-- Consecutive numbering of both families of internal red sites. -/
def radialRedSiteNumberEquiv (k : ℕ) :
    RadialRedSite k ≃ Fin (RadialRedSiteDartCount k) :=
  (Equiv.sumCongr
    (finProdFinEquiv : Fin (k - 1) × Fin k ≃ Fin ((k - 1) * k))
    (finProdFinEquiv : Fin k × Fin (k - 1) ≃ Fin (k * (k - 1)))).trans
    finSumFinEquiv

/-- Arithmetic numbering of boundary and internal blue vertices. -/
def radialTileVertexNumberEquiv (k : ℕ) :
    RadialTileVertexLabel k ≃ Fin (RadialVertexDartCount k) :=
  (Equiv.sumCongr
    (finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4 * k))
    ((Equiv.prodCongr (radialRedSiteNumberEquiv k)
      finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Arithmetic numbering of all three-valent and leaf darts. -/
def radialTileDartNumberEquiv (k : ℕ) :
    RadialTileDart k ≃ Fin (RadialTileDartCount k) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (radialTileVertexNumberEquiv k)
      (Equiv.refl (Fin 3))).trans finProdFinEquiv)
    (finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4 * k))).trans
    finSumFinEquiv

/-- Positive-width dart count in the standard quadratic form. -/
theorem radialTileDartCount_eq (k : ℕ) (hk : 0 < k) :
    RadialTileDartCount k = 12 * k * k + 4 * k := by
  dsimp [RadialTileDartCount, RadialVertexDartCount,
    RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

section FiniteSearch

variable {α β : Type*} [DecidableEq β] {n : ℕ}

/-- A finite search computes an inverse to a surjection when its source
has an explicit numeric enumeration. -/
def finiteSearchInverseOfEquiv (e : α ≃ Fin n)
    (f : α → β) (hsurj : Function.Surjective f) (b : β) : α :=
  let choices := List.ofFn (fun i : Fin n => e.symm i)
  let found := choices.find? (fun a => decide (f a = b))
  have hfound : found.isSome := by
    simp only [found, List.find?_isSome]
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨a, List.mem_ofFn.mpr ⟨e a, e.symm_apply_apply a⟩,
      by simp [ha]⟩
  found.get hfound

/-- The finite search returns an element of the requested fibre. -/
theorem finiteSearchInverseOfEquiv_right (e : α ≃ Fin n)
    (f : α → β) (hsurj : Function.Surjective f) (b : β) :
    f (finiteSearchInverseOfEquiv e f hsurj b) = b := by
  unfold finiteSearchInverseOfEquiv
  let choices := List.ofFn (fun i : Fin n => e.symm i)
  let found := choices.find? (fun a => decide (f a = b))
  have hfound : found.isSome := by
    simp only [found, List.find?_isSome]
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨a, List.mem_ofFn.mpr ⟨e a, e.symm_apply_apply a⟩,
      by simp [ha]⟩
  change f (found.get hfound) = b
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hfound
  change choices.find? (fun a => decide (f a = b)) = some a at ha
  have hpred := List.find?_some (p := fun x : α => decide (f x = b)) ha
  have hget : found.get hfound = a := Option.get_of_eq_some hfound ha
  rw [hget]
  simpa using hpred


end FiniteSearch

/-- The explicit slot classifier with a computable finite-search inverse. -/
def radialTileComputableVertexSlotEquiv (k : ℕ) (hk : 0 < k) :
    RadialTileVertexLabel k ≃ RadialTileSlot k where
  toFun := radialTileVertexLabelSlot hk
  invFun := finiteSearchInverseOfEquiv
    (radialTileVertexNumberEquiv k)
    (radialTileVertexLabelSlot hk)
    (radialTileVertexLabelSlot_surjective hk)
  left_inv := by
    intro label
    have hinj : Function.Injective (radialTileVertexLabelSlot hk) :=
      (radialTileVertexLabelEquiv k hk).injective
    exact hinj (finiteSearchInverseOfEquiv_right
      (radialTileVertexNumberEquiv k)
      (radialTileVertexLabelSlot hk)
      (radialTileVertexLabelSlot_surjective hk)
      (radialTileVertexLabelSlot hk label))
  right_inv := finiteSearchInverseOfEquiv_right
    (radialTileVertexNumberEquiv k)
    (radialTileVertexLabelSlot hk)
    (radialTileVertexLabelSlot_surjective hk)

/-- The computable classifier equals the proof-side equivalence. -/
theorem radialTileComputableVertexSlotEquiv_eq
    (k : ℕ) (hk : 0 < k) :
    radialTileComputableVertexSlotEquiv k hk =
      radialTileVertexLabelEquiv k hk := by
  apply Equiv.ext
  intro label
  rfl

/-- The blue successor obtained from the computable classifier. -/
def radialTileComputableBlueNextLabel (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileVertexLabel k) :=
  ((radialTileComputableVertexSlotEquiv k hk).trans
    (radialTileFinalPerm k hk)).trans
    (radialTileComputableVertexSlotEquiv k hk).symm

/-- The computable blue successor equals the typed successor. -/
theorem radialTileComputableBlueNextLabel_eq
    (k : ℕ) (hk : 0 < k) :
    radialTileComputableBlueNextLabel k hk =
      radialTileBlueNextLabel k hk := by
  simp only [radialTileComputableBlueNextLabel,
    radialTileBlueNextLabel,
    radialTileComputableVertexSlotEquiv_eq]

/-- Computable blue/red edge pairing on typed darts. -/
def radialTileComputableDartMate (k : ℕ) (hk : 0 < k) :
    RadialTileDart k → RadialTileDart k
  | .inl (label, mode) =>
      if mode.val = 0 then
        .inl (radialTileComputableBlueNextLabel k hk label, 1)
      else if mode.val = 1 then
        .inl ((radialTileComputableBlueNextLabel k hk).symm label, 0)
      else match label with
        | .inl port => .inr port
        | .inr (site, side) => .inl (.inr (site, !side), 2)
  | .inr port => .inl (.inl port, 2)

/-- The computable pairing equals the typed pairing pointwise. -/
theorem radialTileComputableDartMate_eq
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    radialTileComputableDartMate k hk dart =
      radialTileDartMate k hk dart := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · simp [radialTileComputableDartMate, radialTileDartMate,
        radialTileComputableBlueNextLabel_eq]
    · simp [radialTileComputableDartMate, radialTileDartMate,
        radialTileComputableBlueNextLabel_eq]
    · rcases label with port | ⟨site, side⟩
      · simp [radialTileComputableDartMate, radialTileDartMate]
      · cases side <;> simp [radialTileComputableDartMate,
          radialTileDartMate]
  · simp [radialTileComputableDartMate, radialTileDartMate]

/-- Full radial tile with arithmetic dart numbers and computable tables. -/
def radialTileArithmeticMapCode (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Source.MapCode where
  dartCount := RadialTileDartCount k
  rotation := fun dart =>
    radialTileDartNumberEquiv k
      (radialTileRotation k ((radialTileDartNumberEquiv k).symm dart))
  pairing := fun dart =>
    radialTileDartNumberEquiv k
      (radialTileComputableDartMate k hk
        ((radialTileDartNumberEquiv k).symm dart))

/-- Arithmetic numbering intertwines the typed vertex rotation. -/
theorem radialTileArithmeticMapCode_rotation_encode
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileArithmeticMapCode k hk).rotation
      (radialTileDartNumberEquiv k dart) =
      radialTileDartNumberEquiv k (radialTileRotation k dart) := by
  simp [radialTileArithmeticMapCode]

/-- Arithmetic numbering intertwines the typed edge pairing. -/
theorem radialTileArithmeticMapCode_pairing_encode
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileArithmeticMapCode k hk).pairing
      (radialTileDartNumberEquiv k dart) =
      radialTileDartNumberEquiv k (radialTileDartMate k hk dart) := by
  simp [radialTileArithmeticMapCode, radialTileComputableDartMate_eq]

/-- The proof-side and arithmetic maps have conjugate rotations. -/
theorem radialTileArithmetic_rotation_commutes
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialTileProofMapCode k hk).dartCount) :
    ((radialTileDartEquivFin k).symm.trans
      (radialTileDartNumberEquiv k))
        ((radialTileProofMapCode k hk).rotation dart) =
      (radialTileArithmeticMapCode k hk).rotation
        (((radialTileDartEquivFin k).symm.trans
          (radialTileDartNumberEquiv k)) dart) := by
  obtain ⟨typed, rfl⟩ := (radialTileDartEquivFin k).surjective dart
  simp [radialTileArithmeticMapCode, radialTileProofMapCode,
    Equiv.trans]

/-- The proof-side and arithmetic maps have conjugate pairings. -/
theorem radialTileArithmetic_pairing_commutes
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialTileProofMapCode k hk).dartCount) :
    ((radialTileDartEquivFin k).symm.trans
      (radialTileDartNumberEquiv k))
        ((radialTileProofMapCode k hk).pairing dart) =
      (radialTileArithmeticMapCode k hk).pairing
        (((radialTileDartEquivFin k).symm.trans
          (radialTileDartNumberEquiv k)) dart) := by
  obtain ⟨typed, rfl⟩ := (radialTileDartEquivFin k).surjective dart
  simp [radialTileArithmeticMapCode, radialTileProofMapCode,
    radialTilePairing, Equiv.trans, radialTileComputableDartMate_eq]
  rfl

/-- Numbering equivalence between the proof-side and arithmetic maps. -/
noncomputable def radialTileProofToArithmeticIso
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Source.MapCode.Isomorphism
      (radialTileProofMapCode k hk)
      (radialTileArithmeticMapCode k hk) where
  dartEquiv :=
    (radialTileDartEquivFin k).symm.trans (radialTileDartNumberEquiv k)
  rotation_commutes := radialTileArithmetic_rotation_commutes k hk
  pairing_commutes := radialTileArithmetic_pairing_commutes k hk

/-- The arithmetic full-tile map is a connected plane map. -/
theorem radialTileArithmeticMapCode_isPlane
    (k : ℕ) (hk : 0 < k) :
    (radialTileArithmeticMapCode k hk).IsPlane :=
  (radialTileProofToArithmeticIso k hk).isPlane_iff.mp
    (radialTileProofMapCode_isPlane_allWidth k hk)

/-- Exact vertex count of the arithmetic full tile. -/
theorem radialTileArithmeticMapCode_vertexCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileArithmeticMapCode k hk).vertexCount =
      4 * k * k + 4 * k := by
  have hiso := (radialTileProofToArithmeticIso k hk).vertexCount_eq
    (radialTileProofMapCode_isPlane_allWidth k hk).1
    (radialTileArithmeticMapCode_isPlane k hk).1
  rw [radialTileProofMapCode_vertexCount k hk] at hiso
  exact hiso.symm

/-- Exact edge count of the arithmetic full tile. -/
theorem radialTileArithmeticMapCode_edgeCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileArithmeticMapCode k hk).edgeCount =
      6 * k * k + 2 * k := by
  exact (radialTileProofToArithmeticIso k hk).edgeCount_eq.symm.trans
    (radialTileProofMapCode_edgeCount k hk)

/-- Its face walk first returns to boundary ports in the oriented cycle. -/
theorem radialTileArithmeticMapCode_boundaryPort_firstReturn
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Source.Permutation.FirstReturnOnEmbedding
      ((radialTileArithmeticMapCode k hk).facePermutation
        (radialTileArithmeticMapCode_isPlane k hk).1)
      (radialBoundaryNext k)
      (fun port : RadialBoundaryPort k =>
        radialTileDartNumberEquiv k
          (.inl
            ((radialTileVertexLabelEquiv k hk).symm
              (radialBoundaryPortSlot hk port), 1))) := by
  let proofCode := radialTileProofMapCode k hk
  let numCode := radialTileArithmeticMapCode k hk
  let iso := radialTileProofToArithmeticIso k hk
  let hproof := radialTileProofMapCode_wellFormed k hk
  let hnum := (radialTileArithmeticMapCode_isPlane k hk).1
  have hconj (dart : Fin proofCode.dartCount) :
      (numCode.facePermutation hnum) (iso.dartEquiv dart) =
        iso.dartEquiv ((proofCode.facePermutation hproof) dart) := by
    exact (iso.faceRotation_commutes dart).symm
  have h := Undec.Core.Holant.Source.Permutation.FirstReturnOnEmbedding.transportAmbient
    (proofCode.facePermutation hproof)
    (numCode.facePermutation hnum)
    (radialBoundaryNext k)
    (fun port : RadialBoundaryPort k =>
      radialTileDartEquivFin k
        (.inl
          ((radialTileVertexLabelEquiv k hk).symm
            (radialBoundaryPortSlot hk port), 1)))
    iso.dartEquiv hconj
    (radialTileProofMapCode_boundaryPort_firstReturn k hk)
  have hemb :
      (iso.dartEquiv ∘ fun port : RadialBoundaryPort k =>
        radialTileDartEquivFin k
          (.inl
            ((radialTileVertexLabelEquiv k hk).symm
              (radialBoundaryPortSlot hk port), 1))) =
      (fun port : RadialBoundaryPort k =>
        radialTileDartNumberEquiv k
          (.inl
            ((radialTileVertexLabelEquiv k hk).symm
              (radialBoundaryPortSlot hk port), 1))) := by
    funext port
    change radialTileDartNumberEquiv k
      ((radialTileDartEquivFin k).symm
        (radialTileDartEquivFin k
          (.inl
            ((radialTileVertexLabelEquiv k hk).symm
              (radialBoundaryPortSlot hk port), 1)))) = _
    simp
  rw [hemb] at h
  exact h

/-- Numeric rotation and pairing rows for the arithmetic full tile. -/
def radialTileArithmeticTables (k : ℕ) (hk : 0 < k) :
    List ℕ × List ℕ :=
  Potts.rawPottsTables (radialTileArithmeticMapCode k hk)

/-- Both table rows have the exact dart count. -/
theorem radialTileArithmeticTables_lengths
    (k : ℕ) (hk : 0 < k) :
    (radialTileArithmeticTables k hk).1.length = RadialTileDartCount k ∧
      (radialTileArithmeticTables k hk).2.length = RadialTileDartCount k := by
  simp [radialTileArithmeticTables, Potts.rawPottsTables,
    radialTileArithmeticMapCode]

/-- Every rotation-table entry matches the typed vertex rotation. -/
theorem radialTileArithmeticTables_rotation_entry
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileArithmeticTables k hk).1[
      (radialTileDartNumberEquiv k dart).val]'(by
        rw [(radialTileArithmeticTables_lengths k hk).1]
        exact (radialTileDartNumberEquiv k dart).isLt) =
      (radialTileDartNumberEquiv k (radialTileRotation k dart)).val := by
  simp only [radialTileArithmeticTables, Potts.rawPottsTables,
    List.getElem_ofFn]
  convert congrArg Fin.val
    (radialTileArithmeticMapCode_rotation_encode k hk dart) using 1
  congr 1

/-- Every pairing-table entry matches the typed edge pairing. -/
theorem radialTileArithmeticTables_pairing_entry
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileArithmeticTables k hk).2[
      (radialTileDartNumberEquiv k dart).val]'(by
        rw [(radialTileArithmeticTables_lengths k hk).2]
        exact (radialTileDartNumberEquiv k dart).isLt) =
      (radialTileDartNumberEquiv k (radialTileDartMate k hk dart)).val := by
  simp only [radialTileArithmeticTables, Potts.rawPottsTables,
    List.getElem_ofFn]
  convert congrArg Fin.val
    (radialTileArithmeticMapCode_pairing_encode k hk dart) using 1
  congr 1

/-- Every printed successor is a valid arithmetic dart number. -/
theorem radialTileArithmeticTables_entries_lt
    (k : ℕ) (hk : 0 < k) :
    (∀ value ∈ (radialTileArithmeticTables k hk).1,
      value < RadialTileDartCount k) ∧
    (∀ value ∈ (radialTileArithmeticTables k hk).2,
      value < RadialTileDartCount k) := by
  constructor
  · intro value hvalue
    change value ∈ List.ofFn (fun dart : Fin (RadialTileDartCount k) =>
      ((radialTileArithmeticMapCode k hk).rotation dart).val) at hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ((radialTileArithmeticMapCode k hk).rotation dart).isLt
  · intro value hvalue
    change value ∈ List.ofFn (fun dart : Fin (RadialTileDartCount k) =>
      ((radialTileArithmeticMapCode k hk).pairing dart).val) at hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ((radialTileArithmeticMapCode k hk).pairing dart).isLt

/-- The arithmetic tile as a certified planar Potts input. -/
def radialTileArithmeticInput (k : ℕ) (hk : 0 < k) :
    PlanarPottsInput :=
  ⟨radialTileArithmeticMapCode k hk,
    radialTileArithmeticMapCode_isPlane k hk⟩

/-- Its public numeric tables are the arithmetic tables. -/
theorem radialTileArithmeticInput_tables
    (k : ℕ) (hk : 0 < k) :
    Potts.numericPottsTables (radialTileArithmeticInput k hk) =
      radialTileArithmeticTables k hk := rfl

/-- Exact count and concatenated table fields of the public word. -/
theorem radialTileArithmeticInput_publicFields
    (k : ℕ) (hk : 0 < k) :
    Potts.numericPottsPublicFields (radialTileArithmeticInput k hk) =
      (RadialTileDartCount k,
        (radialTileArithmeticTables k hk).1 ++
          (radialTileArithmeticTables k hk).2) := rfl

/-- Exact official planar Potts source word of the arithmetic tile. -/
theorem radialTileArithmeticInput_publicWord
    (k : ℕ) (hk : 0 < k) :
    encodePlanarPottsInput (radialTileArithmeticInput k hk) =
      Undec.Core.Holant.Statement.encodePair
        Undec.Core.Holant.Statement.encodeNat
        (Undec.Core.Holant.Statement.encodeList
          Undec.Core.Holant.Statement.encodeNat)
        (RadialTileDartCount k,
          (radialTileArithmeticTables k hk).1 ++
            (radialTileArithmeticTables k hk).2) := by
  rw [Potts.encodePlanarPottsInput_eq_fields,
    radialTileArithmeticInput_publicFields]

end Undec.Core.Holant.Problem
