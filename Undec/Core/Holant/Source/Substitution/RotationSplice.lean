module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Source.CanonicalRotation
public import Undec.Core.Holant.Source.Substitution.PermutationSplice

/-!
# Canonical rotation under boundary-pair deletion

Pair gluing deletes two positions of the distinguished boundary cycle.
This module isolates the corresponding rotation-system fact:

* ordered deletion carries cyclic predecessor to cyclic predecessor;
* internal port cycles are untouched;
* consequently the canonical rotation of the glued shape is exactly the
  old canonical rotation with the selected boundary flags bypassed.

Pairing and face permutations are deliberately handled in separate modules,
so the local topological proof chain remains easy to audit.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Encoding.IndexRemoval

/-- Numeric value of cyclic predecessor on a finite ordered cycle. -/
theorem finRotate_symm_val
    {size : ℕ} (index : Fin size) :
    ((finRotate size).symm index).val =
      if index.val = 0 then size - 1 else index.val - 1 := by
  cases size with
  | zero =>
      exact Fin.elim0 index
  | succ size =>
      haveI : NeZero (size + 1) :=
        ⟨Nat.succ_ne_zero size⟩
      by_cases hzero : index.val = 0
      · have hindex :
            index = (0 : Fin (size + 1)) :=
          Fin.ext hzero
        subst index
        simp
      · rw [ite_eq_right hzero,
          coe_finRotate_symm_of_ne_zero
            (Fin.ne_of_val_ne hzero)]

/-- Ordered deletion of one point carries cyclic predecessor on the old
finite cycle to cyclic predecessor on the compressed finite cycle. -/
theorem removeOneEquiv_erasePoint_finRotate
    {size : ℕ} (removed : Fin size)
    (survivor : {candidate : Fin size // candidate ≠ removed}) :
    removeOneEquivOfIndex removed
        (erasePoint (finRotate size).symm removed survivor) =
      (finRotate (size - 1)).symm
        (removeOneEquivOfIndex removed survivor) := by
  apply Fin.ext
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val,
    finRotate_symm_val,
    Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val,
    erasePoint_apply_val]
  simp only [Fin.ext_iff, apply_ite]
  simp_rw [finRotate_symm_val]
  unfold compressOne removedBelowOne
  split_ifs <;> omega

/-- Relabelling the one-point-deleted cyclic predecessor by canonical
compression gives the smaller cyclic predecessor permutation. -/
theorem transport_removeOne_erasePoint_finRotate
    {size : ℕ} (removed : Fin size) :
    transport (removeOneEquivOfIndex removed)
        (erasePoint (finRotate size).symm removed) =
      (finRotate (size - 1)).symm := by
  apply Equiv.ext
  intro point
  let survivor :=
    (removeOneEquivOfIndex removed).symm point
  simp only [transport, Equiv.trans_apply]
  change
    removeOneEquivOfIndex removed
        (erasePoint (finRotate size).symm
          removed
          ((removeOneEquivOfIndex removed).symm point)) =
      (finRotate (size - 1)).symm point
  simpa [survivor] using
    removeOneEquiv_erasePoint_finRotate
      removed survivor

/-- Sequential order-preserving compression of the nested carrier used by
two successive point deletions. -/
def sequentialRemoveTwoEquiv
    {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second) :
    {candidate : {value : Fin size // value ≠ first} //
      candidate ≠ secondAfterFirst hdistinct} ≃
      Fin (size - 2) :=
  let firstCompression :=
    removeOneEquivOfIndex first
  let secondSurvivor :=
    secondAfterFirst hdistinct
  let secondCompressed :=
    firstCompression secondSurvivor
  (complementEquiv
      firstCompression secondSurvivor).trans
    ((removeOneEquivOfIndex secondCompressed).trans
      (finCongr (by omega)))

/-- Sequential compression erases to the same proof-free numeric index as
canonical simultaneous two-point compression. -/
theorem sequentialRemoveTwoEquiv_val
    {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (candidate :
      {value : {value : Fin size // value ≠ first} //
        value ≠ secondAfterFirst hdistinct}) :
    (sequentialRemoveTwoEquiv
        first second hdistinct candidate).val =
      compressTwo first.val second.val
        candidate.val.val.val := by
  unfold sequentialRemoveTwoEquiv
  simp only [Equiv.trans_apply, finCongr_apply_coe]
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val]
  change
    compressOne
        (removeOneEquivOfIndex first
          (secondAfterFirst hdistinct)).val
        (removeOneEquivOfIndex first
          candidate.val).val =
      compressTwo first.val second.val
        candidate.val.val.val
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val,
    Undec.Core.Holant.Encoding.IndexRemoval.removeOneEquivOfIndex_val]
  change
    compressOne
        (compressOne first.val second.val)
        (compressOne first.val candidate.val.val.val) =
      compressTwo first.val second.val
        candidate.val.val.val
  unfold compressOne removedBelowOne
    compressTwo removedBelow
  split_ifs <;> omega

/-- Sequential compression and flat simultaneous compression are exactly
the same order-preserving labelling after flattening the survivor subtype. -/
theorem sequentialRemoveTwoEquiv_eq_removeTwo
    {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (candidate :
      {value : {value : Fin size // value ≠ first} //
        value ≠ secondAfterFirst hdistinct}) :
    sequentialRemoveTwoEquiv first second hdistinct candidate =
      removeTwoEquivOfDistinct first second hdistinct
        (nestedPairSurvivorEquiv hdistinct candidate) := by
  apply Fin.ext
  rw [sequentialRemoveTwoEquiv_val,
    Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
  rfl

/-- `finCongr` carries cyclic predecessor across a proof of equal
cardinalities. -/
theorem finCongr_intertwines_finRotate
    {firstSize secondSize : ℕ}
    (hsize : firstSize = secondSize)
    (index : Fin firstSize) :
    finCongr hsize ((finRotate firstSize).symm index) =
      (finRotate secondSize).symm (finCongr hsize index) := by
  subst secondSize
  rfl

/-- Two successive one-point cyclic-deletion theorems on the nested
survivor carrier. -/
theorem sequentialRemoveTwoEquiv_erasePairNested_finRotate
    {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (candidate :
      {value : {value : Fin size // value ≠ first} //
        value ≠ secondAfterFirst hdistinct}) :
    sequentialRemoveTwoEquiv first second hdistinct
        (erasePairNested
          (finRotate size).symm
          first second hdistinct candidate) =
      (finRotate (size - 2)).symm
        (sequentialRemoveTwoEquiv
          first second hdistinct candidate) := by
  let firstCompression :=
    removeOneEquivOfIndex first
  let secondSurvivor :=
    secondAfterFirst hdistinct
  let secondCompressed :=
    firstCompression secondSurvivor
  let survivorCompression :=
    complementEquiv firstCompression secondSurvivor
  let secondCompression :=
    removeOneEquivOfIndex secondCompressed
  let hsize :
      (size - 1) - 1 = size - 2 := by
    omega
  have hnatural :=
    complementEquiv_intertwines_erasePoint
      firstCompression
      (erasePoint (finRotate size).symm first)
      secondSurvivor candidate
  have hfirstTransport :
      transport firstCompression
          (erasePoint (finRotate size).symm first) =
        (finRotate (size - 1)).symm :=
    transport_removeOne_erasePoint_finRotate first
  rw [hfirstTransport] at hnatural
  have hsecond :=
    removeOneEquiv_erasePoint_finRotate
      secondCompressed
      (survivorCompression candidate)
  change
    finCongr hsize
        (secondCompression
          (survivorCompression
            (erasePoint
              (erasePoint (finRotate size).symm first)
              secondSurvivor candidate))) =
      (finRotate (size - 2)).symm
        (finCongr hsize
          (secondCompression
            (survivorCompression candidate)))
  rw [hnatural, hsecond,
    finCongr_intertwines_finRotate]

/-- Ordered deletion of two points carries cyclic predecessor on the old
finite cycle to cyclic predecessor on the compressed finite cycle. -/
theorem removeTwoEquiv_erasePair_finRotate
    {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (survivor : PairSurvivor first second) :
    removeTwoEquivOfDistinct first second hdistinct
        (erasePair (finRotate size).symm
          first second hdistinct survivor) =
      (finRotate (size - 2)).symm
        (removeTwoEquivOfDistinct
          first second hdistinct survivor) := by
  let nested :=
    (nestedPairSurvivorEquiv hdistinct).symm survivor
  have hintertwines :=
    nestedPairSurvivorEquiv_intertwines
      (finRotate size).symm
      first second hdistinct nested
  have hsequential :=
    sequentialRemoveTwoEquiv_erasePairNested_finRotate
      first second hdistinct nested
  calc
    removeTwoEquivOfDistinct first second hdistinct
        (erasePair (finRotate size).symm
          first second hdistinct survivor) =
      removeTwoEquivOfDistinct first second hdistinct
        (nestedPairSurvivorEquiv hdistinct
          (erasePairNested
            (finRotate size).symm
            first second hdistinct nested)) := by
              rw [hintertwines]
              simp [nested]
    _ =
      sequentialRemoveTwoEquiv first second hdistinct
        (erasePairNested
          (finRotate size).symm
          first second hdistinct nested) :=
        (sequentialRemoveTwoEquiv_eq_removeTwo
          first second hdistinct
          (erasePairNested
            (finRotate size).symm
            first second hdistinct nested)).symm
    _ =
      (finRotate (size - 2)).symm
        (sequentialRemoveTwoEquiv
          first second hdistinct nested) :=
        hsequential
    _ =
      (finRotate (size - 2)).symm
        (removeTwoEquivOfDistinct first second hdistinct
          (nestedPairSurvivorEquiv hdistinct nested)) := by
            rw [sequentialRemoveTwoEquiv_eq_removeTwo]
    _ =
      (finRotate (size - 2)).symm
        (removeTwoEquivOfDistinct
          first second hdistinct survivor) := by
            simp [nested]

end Undec.Core.Holant.Source.Permutation

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- An internal port flag, with the explicit evidence that it survives
deletion of two boundary flags. -/
def portFlagPairSurvivor
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    Permutation.PairSurvivor
      (code.boundaryFlag first)
      (code.boundaryFlag second) :=
  ⟨code.portFlag vertex port,
    (code.structuralDiagram hwellFormed).portFlag_ne_boundaryFlag
      vertex port first,
    (code.structuralDiagram hwellFormed).portFlag_ne_boundaryFlag
      vertex port second⟩

/-- A surviving boundary position mapped to its boundary flag after one
selected boundary flag is deleted. -/
def boundaryFlagOneSurvivor
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (selected : Fin code.boundaryCount)
    (candidate :
      {boundary : Fin code.boundaryCount //
        boundary ≠ selected}) :
    {flag : Fin code.flagCount //
      flag ≠ code.boundaryFlag selected} :=
  ⟨code.boundaryFlag candidate.val,
    fun hequal =>
      candidate.prop
        (code.boundaryFlag_injective
          hwellFormed hequal)⟩

/-- A surviving boundary position mapped to its boundary flag after two
selected boundary flags are deleted. -/
def boundaryFlagPairSurvivor
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (candidate : Permutation.PairSurvivor first second) :
    Permutation.PairSurvivor
      (code.boundaryFlag first)
      (code.boundaryFlag second) :=
  ⟨code.boundaryFlag candidate.val,
    fun hequal =>
      candidate.prop.1
        (code.boundaryFlag_injective
          hwellFormed hequal),
    fun hequal =>
      candidate.prop.2
        (code.boundaryFlag_injective
          hwellFormed hequal)⟩

/-- Deleting one boundary flag from canonical flag rotation agrees exactly
with deleting its boundary position from cyclic predecessor. -/
theorem erasePoint_canonicalRotation_boundary
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (selected : Fin code.boundaryCount)
    (candidate :
      {boundary : Fin code.boundaryCount //
        boundary ≠ selected}) :
    Permutation.erasePoint
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag selected)
        (boundaryFlagOneSurvivor
          code hwellFormed selected candidate) =
      boundaryFlagOneSurvivor code hwellFormed selected
        (Permutation.erasePoint
          (finRotate code.boundaryCount).symm
          selected candidate) := by
  apply Subtype.ext
  change
    (Permutation.erasePoint
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag selected)
      (boundaryFlagOneSurvivor
        code hwellFormed selected candidate)).val =
      code.boundaryFlag
        ((Permutation.erasePoint
          (finRotate code.boundaryCount).symm
          selected candidate).val)
  rw [Permutation.erasePoint_apply_val,
    Permutation.erasePoint_apply_val]
  change
    (if
        canonicalRotation code hwellFormed
            (code.boundaryFlag candidate.val) =
          code.boundaryFlag selected
      then
        canonicalRotation code hwellFormed
          (code.boundaryFlag selected)
      else
        canonicalRotation code hwellFormed
          (code.boundaryFlag candidate.val)) =
      code.boundaryFlag
        (if
            (finRotate code.boundaryCount).symm
                candidate.val =
              selected
          then
            (finRotate code.boundaryCount).symm selected
          else
            (finRotate code.boundaryCount).symm
              candidate.val)
  simp_rw [canonicalRotation_boundary]
  by_cases hselected :
      (finRotate code.boundaryCount).symm
          candidate.val =
        selected
  · rw [ite_eq_left hselected,
      ite_eq_left (congrArg code.boundaryFlag hselected)]
  · rw [ite_eq_right hselected,
      ite_eq_right (fun hequal =>
        hselected
          (code.boundaryFlag_injective
            hwellFormed hequal))]

/-- Deleting two boundary flags from canonical flag rotation agrees exactly
with deleting their two positions from cyclic predecessor. -/
theorem erasePair_canonicalRotation_boundary
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (candidate : Permutation.PairSurvivor first second) :
    Permutation.erasePair
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct)
        (boundaryFlagPairSurvivor
          code hwellFormed first second candidate) =
      boundaryFlagPairSurvivor
        code hwellFormed first second
        (Permutation.erasePair
          (finRotate code.boundaryCount).symm
          first second hdistinct candidate) := by
  let hflagDistinct :=
    code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct
  have hcandidate :
      Permutation.erasePoint
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (Permutation.pairSurvivorAfterFirst
            (boundaryFlagPairSurvivor
              code hwellFormed first second candidate)) =
        boundaryFlagOneSurvivor code hwellFormed first
          (Permutation.erasePoint
            (finRotate code.boundaryCount).symm first
            (Permutation.pairSurvivorAfterFirst candidate)) := by
    simpa [Permutation.pairSurvivorAfterFirst,
      boundaryFlagPairSurvivor,
      boundaryFlagOneSurvivor] using
      erasePoint_canonicalRotation_boundary
        code hwellFormed first
        (Permutation.pairSurvivorAfterFirst candidate)
  have hsecond :
      Permutation.erasePoint
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (Permutation.secondAfterFirst hflagDistinct) =
        boundaryFlagOneSurvivor code hwellFormed first
          (Permutation.erasePoint
            (finRotate code.boundaryCount).symm first
            (Permutation.secondAfterFirst hdistinct)) := by
    simpa [Permutation.secondAfterFirst,
      boundaryFlagOneSurvivor] using
      erasePoint_canonicalRotation_boundary
        code hwellFormed first
        (Permutation.secondAfterFirst hdistinct)
  apply Subtype.ext
  change
    (Permutation.erasePair
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      hflagDistinct
      (boundaryFlagPairSurvivor
        code hwellFormed first second candidate)).val =
      code.boundaryFlag
        ((Permutation.erasePair
          (finRotate code.boundaryCount).symm
          first second hdistinct candidate).val)
  rw [Permutation.erasePair_apply_val,
    Permutation.erasePair_apply_val]
  rw [hcandidate, hsecond]
  by_cases hstage :
      Permutation.erasePoint
          (finRotate code.boundaryCount).symm first
          (Permutation.pairSurvivorAfterFirst candidate) =
        Permutation.secondAfterFirst hdistinct
  · have hstageFlag :
        boundaryFlagOneSurvivor code hwellFormed first
            (Permutation.erasePoint
              (finRotate code.boundaryCount).symm first
              (Permutation.pairSurvivorAfterFirst candidate)) =
          Permutation.secondAfterFirst hflagDistinct := by
      apply Subtype.ext
      exact congrArg code.boundaryFlag
        (congrArg Subtype.val hstage)
    rw [ite_eq_left hstage, ite_eq_left hstageFlag]
    rfl
  · have hstageFlag :
        boundaryFlagOneSurvivor code hwellFormed first
            (Permutation.erasePoint
              (finRotate code.boundaryCount).symm first
              (Permutation.pairSurvivorAfterFirst candidate)) ≠
          Permutation.secondAfterFirst hflagDistinct := by
      intro hequal
      apply hstage
      apply Subtype.ext
      apply code.boundaryFlag_injective hwellFormed
      exact congrArg Subtype.val hequal
    rw [ite_eq_right hstage, ite_eq_right hstageFlag]
    rfl

/-- Canonical flag compression maps an old internal port flag to the same
port of the glued code. -/
theorem survivingFlagEquiv_portFlagPairSurvivor
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (portFlagPairSurvivor
          code hwellFormed first second vertex port) =
      (code.gluePair hwellFormed
        first second hdistinct).portFlag vertex port := by
  apply Fin.ext
  rw [Undec.Core.Holant.Diagram.ShapeCode.survivingFlagEquiv_val,
    Undec.Core.Holant.Diagram.ShapeCode.gluePair_portFlag_val]
  rfl

/-- Canonical flag compression and canonical boundary compression commute
with the boundary-flag table. -/
theorem survivingFlagEquiv_boundaryFlagPairSurvivor
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (candidate : Permutation.PairSurvivor first second) :
    code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (boundaryFlagPairSurvivor
          code hwellFormed first second candidate) =
      (code.gluePair hwellFormed
        first second hdistinct).boundaryFlag
        (Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct candidate) := by
  apply Fin.ext
  rw [Undec.Core.Holant.Diagram.ShapeCode.survivingFlagEquiv_val,
    Undec.Core.Holant.Diagram.ShapeCode.gluePair_boundaryFlag_val]
  simp
  rfl

/-- Deleting boundary flags leaves every internal-port rotation step
unchanged. -/
theorem erasePair_canonicalRotation_port
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    Permutation.erasePair
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct)
        (portFlagPairSurvivor
          code hwellFormed first second vertex port) =
      portFlagPairSurvivor
        code hwellFormed first second vertex
        ((finRotate (code.arity vertex)).symm port) := by
  have hneFirst :
      canonicalRotation code hwellFormed
          (code.portFlag vertex port) ≠
        code.boundaryFlag first := by
    rw [canonicalRotation_port]
    exact
      (code.structuralDiagram
        hwellFormed).portFlag_ne_boundaryFlag
          vertex
          ((finRotate (code.arity vertex)).symm port)
          first
  have hneSecond :
      canonicalRotation code hwellFormed
          (code.portFlag vertex port) ≠
        code.boundaryFlag second := by
    rw [canonicalRotation_port]
    exact
      (code.structuralDiagram
        hwellFormed).portFlag_ne_boundaryFlag
          vertex
          ((finRotate (code.arity vertex)).symm port)
          second
  have hstep :=
    Permutation.erasePair_apply_of_image_ne
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      (portFlagPairSurvivor
        code hwellFormed first second vertex port)
      hneFirst hneSecond
  apply Subtype.ext
  calc
    (Permutation.erasePair
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      (portFlagPairSurvivor
        code hwellFormed first second vertex port)).val =
        canonicalRotation code hwellFormed
          (code.portFlag vertex port) :=
      congrArg Subtype.val hstep
    _ =
        code.portFlag vertex
          ((finRotate (code.arity vertex)).symm port) :=
      canonicalRotation_port
        code hwellFormed vertex port
    _ =
      (portFlagPairSurvivor
        code hwellFormed first second vertex
        ((finRotate (code.arity vertex)).symm port)).val :=
      rfl

/-- On an internal port flag, canonical rotation after pair gluing
intertwines the deleted old rotation through canonical flag compression. -/
theorem gluePair_rotation_intertwines_port
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct
          (portFlagPairSurvivor
            code hwellFormed first second vertex port)) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          (portFlagPairSurvivor
            code hwellFormed first second vertex port)) := by
  let glued :=
    code.gluePair hwellFormed first second hdistinct
  let hglued :=
    code.gluePair_wellFormed
      hwellFormed first second hdistinct
  let nextPort :=
    (finRotate (code.arity vertex)).symm port
  have hinput :=
    survivingFlagEquiv_portFlagPairSurvivor
      code hwellFormed first second hdistinct vertex port
  have hnext :=
    survivingFlagEquiv_portFlagPairSurvivor
      code hwellFormed first second hdistinct vertex nextPort
  have herased :=
    erasePair_canonicalRotation_port
      code hwellFormed first second hdistinct vertex port
  calc
    canonicalRotation glued hglued
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct
          (portFlagPairSurvivor
            code hwellFormed first second vertex port)) =
      canonicalRotation glued hglued
        (glued.portFlag vertex port) := by
          rw [hinput]
    _ =
      glued.portFlag vertex
        ((finRotate (glued.arity vertex)).symm port) :=
      canonicalRotation_port
        glued hglued vertex port
    _ =
      glued.portFlag vertex nextPort := by
        rfl
    _ =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (portFlagPairSurvivor
          code hwellFormed first second vertex nextPort) :=
      hnext.symm
    _ =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          (portFlagPairSurvivor
            code hwellFormed first second vertex port)) :=
      congrArg
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct)
        herased.symm

/-- On a boundary flag, canonical rotation after pair gluing intertwines the
deleted old rotation through the two canonical order compressions. -/
theorem gluePair_rotation_intertwines_boundary
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (candidate : Permutation.PairSurvivor first second) :
    canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct
          (boundaryFlagPairSurvivor
            code hwellFormed first second candidate)) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          (boundaryFlagPairSurvivor
            code hwellFormed first second candidate)) := by
  let boundaryEquiv :=
    Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct
  let erasedBoundary :=
    Permutation.erasePair
      (finRotate code.boundaryCount).symm
      first second hdistinct candidate
  have hboundaryRotation :=
    Permutation.removeTwoEquiv_erasePair_finRotate
      first second hdistinct candidate
  have hflagRotation :=
    erasePair_canonicalRotation_boundary
      code hwellFormed first second hdistinct candidate
  calc
    canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct
          (boundaryFlagPairSurvivor
            code hwellFormed first second candidate)) =
      canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        ((code.gluePair hwellFormed
          first second hdistinct).boundaryFlag
          (boundaryEquiv candidate)) := by
            rw [survivingFlagEquiv_boundaryFlagPairSurvivor]
    _ =
      (code.gluePair hwellFormed
        first second hdistinct).boundaryFlag
        ((finRotate (code.boundaryCount - 2)).symm
          (boundaryEquiv candidate)) := by
            rw [canonicalRotation_boundary]
    _ =
      (code.gluePair hwellFormed
        first second hdistinct).boundaryFlag
        (boundaryEquiv erasedBoundary) := by
            exact congrArg
              (code.gluePair hwellFormed
                first second hdistinct).boundaryFlag
              hboundaryRotation.symm
    _ =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (boundaryFlagPairSurvivor
          code hwellFormed first second erasedBoundary) := by
            rw [survivingFlagEquiv_boundaryFlagPairSurvivor]
    _ =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          (boundaryFlagPairSurvivor
            code hwellFormed first second candidate)) := by
              exact congrArg
                (code.survivingFlagEquiv hwellFormed
                  first second hdistinct)
                hflagRotation.symm

/-- Canonical rotation after dependent pair gluing is exactly the old
canonical rotation with the two selected boundary flags bypassed, transported
through canonical survivor compression. -/
theorem gluePair_rotation_intertwines_erasePair
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (survivor :
      Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :
    canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct survivor) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          survivor) := by
  cases hattach : code.attach survivor.val with
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwellFormed.portFlag_complete
          vertex survivor.val hattach
      have hsurvivor :
          survivor =
            portFlagPairSurvivor
              code hwellFormed first second vertex port := by
        apply Subtype.ext
        exact hport.symm
      rw [hsurvivor]
      exact
        gluePair_rotation_intertwines_port
          code hwellFormed first second hdistinct
          vertex port
  | inr boundary =>
      have hboundary :=
        hwellFormed.boundaryFlag_complete
          boundary survivor.val hattach
      have hneFirst : boundary ≠ first := by
        intro hequal
        apply survivor.prop.1
        rw [hboundary, hequal]
      have hneSecond : boundary ≠ second := by
        intro hequal
        apply survivor.prop.2
        rw [hboundary, hequal]
      let boundarySurvivor :
          Permutation.PairSurvivor first second :=
        ⟨boundary, hneFirst, hneSecond⟩
      have hsurvivor :
          survivor =
            boundaryFlagPairSurvivor
              code hwellFormed first second
              boundarySurvivor := by
        apply Subtype.ext
        exact hboundary
      rw [hsurvivor]
      exact
        gluePair_rotation_intertwines_boundary
          code hwellFormed first second hdistinct
          boundarySurvivor

end ShapeCode

end Undec.Core.Holant.Source
