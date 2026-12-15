module

public import Undec.Core.Holant.Source.MapDisjointTwoInputRightArc

/-!
# Protected face arcs through a finite corner-join schedule

All joins use the same numbered dart carrier. Their rotation targets
are recorded at the moment of each join. If a face arc in the initial
map avoids every recorded target, the same numbered arc survives the
whole schedule pointwise. The join sites need not be distinct or
planar; those properties can be supplied separately by a caller.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

/-- A map whose dart carrier has a fixed size, allowing a literal
list of numbered corner pairs to be applied at every stage. -/
abbrev FixedDartMap (n : ℕ) := {code : MapCode // code.dartCount = n}

namespace FixedDartMap

def join {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) : FixedDartMap n :=
  ⟨state.val.joinVertexCorners
      (Fin.cast state.property.symm site.1)
      (Fin.cast state.property.symm site.2),
    state.property⟩

def faceStep {n : ℕ} (state : FixedDartMap n) : Fin n → Fin n :=
  fun dart => Fin.cast state.property
    (state.val.faceRotation (Fin.cast state.property.symm dart))

def rotationTarget {n : ℕ} (state : FixedDartMap n)
    (dart : Fin n) : Fin n :=
  Fin.cast state.property
    (state.val.rotation (Fin.cast state.property.symm dart))

theorem faceStep_iterate {n : ℕ} (state : FixedDartMap n)
    (count : ℕ) (start : Fin n) :
    (state.faceStep^[count]) start =
      Fin.cast state.property
        ((state.val.faceRotation^[count])
          (Fin.cast state.property.symm start)) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih,
        Function.iterate_succ_apply']
      apply Fin.ext
      simp [faceStep]

def joinFold {n : ℕ} (state : FixedDartMap n)
    (sites : List (Fin n × Fin n)) : FixedDartMap n :=
  sites.foldl join state

/-- The actual rotation targets of every scheduled join, evaluated
against the map just before that join. -/
def joinTargets {n : ℕ} (state : FixedDartMap n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | site :: rest =>
      (state.rotationTarget site.1, state.rotationTarget site.2) ::
        joinTargets (state.join site) rest

theorem join_wellFormed {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) (site : Fin n × Fin n) :
    (state.join site).val.WellFormed :=
  state.val.joinVertexCorners_wellFormed hwell _ _

theorem joinFold_wellFormed {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n)) :
    (state.joinFold sites).val.WellFormed := by
  induction sites generalizing state with
  | nil => exact hwell
  | cons site rest ih =>
      exact ih (state.join site) (state.join_wellFormed hwell site)

/-- The first scheduled corner join leaves the initial arc unchanged
at every index, provided that arc avoids this join's two current
rotation targets. -/
theorem join_faceStep_iterate_eq_of_safeWalk
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) (start : Fin n) (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (state.faceStep^[step]) start ≠ state.rotationTarget site.1 ∧
      (state.faceStep^[step]) start ≠ state.rotationTarget site.2) :
    ((state.join site).faceStep^[count]) start =
      (state.faceStep^[count]) start := by
  have hsafe : ∀ step : ℕ, 0 < step → step ≤ count →
      (state.val.faceRotation^[step])
          (Fin.cast state.property.symm start) ≠
          state.val.rotation (Fin.cast state.property.symm site.1) ∧
      (state.val.faceRotation^[step])
          (Fin.cast state.property.symm start) ≠
          state.val.rotation (Fin.cast state.property.symm site.2) := by
    intro step hpositive hle
    have h := havoids step hpositive hle
    rw [state.faceStep_iterate] at h
    exact ⟨fun heq => h.1 (congrArg (Fin.cast state.property) heq),
      fun heq => h.2 (congrArg (Fin.cast state.property) heq)⟩
  have hraw := state.val.joinVertexCorners_faceRotation_iterate_eq_of_safeWalk
    hwell (Fin.cast state.property.symm site.1)
    (Fin.cast state.property.symm site.2)
    (Fin.cast state.property.symm start) count hsafe
  rw [(state.join site).faceStep_iterate,
    state.faceStep_iterate]
  exact congrArg (Fin.cast state.property) hraw

/-- An initial face arc survives every finite corner join when each
positive visited dart avoids each join's rotation targets as they
exist immediately before that join. This includes joins inserted on
either side of any designated pair of input attachments. -/
theorem joinFold_faceStep_iterate_eq_of_safeWalk
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (start : Fin n) (count : ℕ)
    (hsafe : ∀ target ∈ state.joinTargets sites,
      ∀ step : ℕ, 0 < step → step ≤ count →
        (state.faceStep^[step]) start ≠ target.1 ∧
        (state.faceStep^[step]) start ≠ target.2) :
    ((state.joinFold sites).faceStep^[count]) start =
      (state.faceStep^[count]) start := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      have hhead : ∀ step : ℕ, 0 < step → step ≤ count →
          (state.faceStep^[step]) start ≠
              state.rotationTarget site.1 ∧
          (state.faceStep^[step]) start ≠
              state.rotationTarget site.2 := by
        intro step hpositive hle
        exact hsafe
          (state.rotationTarget site.1, state.rotationTarget site.2)
          (by simp [joinTargets]) step hpositive hle
      have hheadWalk (step : ℕ) (hle : step ≤ count) :
          ((state.join site).faceStep^[step]) start =
            (state.faceStep^[step]) start :=
        state.join_faceStep_iterate_eq_of_safeWalk hwell site start step
          (fun visit hpositive hvisit =>
            hhead visit hpositive (Nat.le_trans hvisit hle))
      have htail : ∀ target ∈ (state.join site).joinTargets rest,
          ∀ step : ℕ, 0 < step → step ≤ count →
            ((state.join site).faceStep^[step]) start ≠ target.1 ∧
            ((state.join site).faceStep^[step]) start ≠ target.2 := by
        intro target htarget step hpositive hle
        rw [hheadWalk step hle]
        exact hsafe target (by simp [joinTargets, htarget])
          step hpositive hle
      change (((state.join site).joinFold rest).faceStep^[count]) start =
        (state.faceStep^[count]) start
      exact (ih (state.join site)
        (state.join_wellFormed hwell site) htail).trans
          (hheadWalk count le_rfl)

/-- The exact surviving walk is a face corridor in the terminal
well-formed map. -/
theorem joinFold_sameFace_of_safeWalk
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (start finish : Fin n) (count : ℕ)
    (hwalk : (state.faceStep^[count]) start = finish)
    (hsafe : ∀ target ∈ state.joinTargets sites,
      ∀ step : ℕ, 0 < step → step ≤ count →
        (state.faceStep^[step]) start ≠ target.1 ∧
        (state.faceStep^[step]) start ≠ target.2) :
    let final := state.joinFold sites
    (final.val.facePermutation (state.joinFold_wellFormed hwell sites)).SameCycle
      (Fin.cast final.property.symm start)
      (Fin.cast final.property.symm finish) := by
  let final := state.joinFold sites
  have hfinal : (final.faceStep^[count]) start = finish :=
    (state.joinFold_faceStep_iterate_eq_of_safeWalk
      hwell sites start count hsafe).trans hwalk
  have hraw :
      (final.val.faceRotation^[count])
          (Fin.cast final.property.symm start) =
        Fin.cast final.property.symm finish := by
    have hcast := congrArg (Fin.cast final.property.symm) hfinal
    rw [final.faceStep_iterate] at hcast
    simpa using hcast
  refine ⟨(count : ℤ), ?_⟩
  rw [zpow_natCast,
    final.val.facePermutation_pow_apply_eq_iterate
      (state.joinFold_wellFormed hwell sites)]
  exact hraw

end FixedDartMap

namespace MapCode

/-- The disjoint host and cell on their shared fixed dart carrier. -/
def disjointSumState (host cell : MapCode) :
    FixedDartMap (host.disjointSum cell).dartCount :=
  ⟨host.disjointSum cell, rfl⟩

theorem disjointSumState_rightFaceStep
    (host cell : MapCode)
    (start : Fin cell.dartCount) (count : ℕ) :
    ((host.disjointSumState cell).faceStep^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((cell.faceRotation^[count]) start)) := by
  change ((host.disjointSum cell).faceRotation^[count])
      (finSumFinEquiv (Sum.inr start)) = _
  exact host.disjointSum_faceRotation_iterate_right cell start count

/-- A right-cell arc survives an arbitrary finite order of host/cell
corner joins, including stationary joins interleaved before or after
distinguished input attachments, when it avoids their dynamic target
list. -/
theorem disjointSum_joinFold_rightFaceWalk
    (host cell : MapCode)
    (hhost : host.WellFormed) (hcell : cell.WellFormed)
    (sites : List (Fin (host.disjointSum cell).dartCount ×
      Fin (host.disjointSum cell).dartCount))
    (start : Fin cell.dartCount) (count : ℕ)
    (hsafe : ∀ target ∈ (host.disjointSumState cell).joinTargets sites,
      ∀ step : ℕ, 0 < step → step ≤ count →
        finSumFinEquiv (Sum.inr
          ((cell.faceRotation^[step]) start)) ≠ target.1 ∧
        finSumFinEquiv (Sum.inr
          ((cell.faceRotation^[step]) start)) ≠ target.2) :
    (((host.disjointSumState cell).joinFold sites).faceStep^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((cell.faceRotation^[count]) start)) := by
  let state := host.disjointSumState cell
  have hstate : state.val.WellFormed :=
    host.disjointSum_wellFormed cell hhost hcell
  have hsafe' : ∀ target ∈ state.joinTargets sites,
      ∀ step : ℕ, 0 < step → step ≤ count →
        (state.faceStep^[step])
            (finSumFinEquiv (Sum.inr start)) ≠ target.1 ∧
        (state.faceStep^[step])
            (finSumFinEquiv (Sum.inr start)) ≠ target.2 := by
    intro target htarget step hpositive hle
    rw [host.disjointSumState_rightFaceStep cell start step]
    exact hsafe target htarget step hpositive hle
  exact (state.joinFold_faceStep_iterate_eq_of_safeWalk
    hstate sites (finSumFinEquiv (Sum.inr start)) count hsafe').trans
      (host.disjointSumState_rightFaceStep cell start count)

/-- The two-input attachment, viewed on its fixed numbered carrier so
that further corner joins can be listed without index transports. -/
def disjointSumTwoInputState
    (host cell : MapCode)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond : Fin cell.dartCount) :
    FixedDartMap
      (host.disjointSumTwoInputJoin cell
        hostFirst hostSecond cellFirst cellSecond).dartCount :=
  ⟨host.disjointSumTwoInputJoin cell
      hostFirst hostSecond cellFirst cellSecond, rfl⟩

/-- The protected right-cell arc survives the two input joins when
its positive visits avoid the two input rotation targets. -/
theorem disjointSumTwoInputState_rightFaceStep
    (host cell : MapCode)
    (hhost : host.WellFormed) (hcell : cell.WellFormed)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond start : Fin cell.dartCount)
    (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (cell.faceRotation^[step]) start ≠ cell.rotation cellFirst ∧
      (cell.faceRotation^[step]) start ≠ cell.rotation cellSecond) :
    let state := host.disjointSumTwoInputState cell
      hostFirst hostSecond cellFirst cellSecond
    (state.faceStep^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((cell.faceRotation^[count]) start)) := by
  change
    ((host.disjointSumTwoInputJoin cell
      hostFirst hostSecond cellFirst cellSecond).faceRotation^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((cell.faceRotation^[count]) start))
  exact host.disjointSumTwoInputJoin_rightFaceWalk cell
    hhost hcell hostFirst hostSecond
    cellFirst cellSecond start count havoids

/-- An arbitrary finite sequence of further corner joins preserves
the original right-cell arc. The extra joins may precede or follow
one another in any order. Their rotation targets are evaluated in
the current map, and every protected positive visit must avoid them.
Planarity or component separation of those joins is a separate
resource of the embedding construction. -/
theorem disjointSumTwoInputJoin_furtherJoins_rightFaceWalk
    (host cell : MapCode)
    (hhost : host.WellFormed) (hcell : cell.WellFormed)
    (hostFirst hostSecond : Fin host.dartCount)
    (cellFirst cellSecond start : Fin cell.dartCount)
    (count : ℕ)
    (sites : List (Fin
      (host.disjointSumTwoInputJoin cell hostFirst hostSecond
        cellFirst cellSecond).dartCount ×
      Fin (host.disjointSumTwoInputJoin cell hostFirst hostSecond
        cellFirst cellSecond).dartCount))
    (hinputs : ∀ step : ℕ, 0 < step → step ≤ count →
      (cell.faceRotation^[step]) start ≠ cell.rotation cellFirst ∧
      (cell.faceRotation^[step]) start ≠ cell.rotation cellSecond)
    (hextras :
      let state := host.disjointSumTwoInputState cell
        hostFirst hostSecond cellFirst cellSecond
      ∀ target ∈ state.joinTargets sites,
        ∀ step : ℕ, 0 < step → step ≤ count →
          finSumFinEquiv (Sum.inr
            ((cell.faceRotation^[step]) start)) ≠ target.1 ∧
          finSumFinEquiv (Sum.inr
            ((cell.faceRotation^[step]) start)) ≠ target.2) :
    let state := host.disjointSumTwoInputState cell
      hostFirst hostSecond cellFirst cellSecond
    ((state.joinFold sites).faceStep^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((cell.faceRotation^[count]) start)) := by
  let state := host.disjointSumTwoInputState cell
    hostFirst hostSecond cellFirst cellSecond
  have hstate : state.val.WellFormed :=
    host.disjointSumTwoInputJoin_wellFormed cell hhost hcell
      hostFirst hostSecond cellFirst cellSecond
  have hsafe : ∀ target ∈ state.joinTargets sites,
      ∀ step : ℕ, 0 < step → step ≤ count →
        (state.faceStep^[step])
            (finSumFinEquiv (Sum.inr start)) ≠ target.1 ∧
        (state.faceStep^[step])
            (finSumFinEquiv (Sum.inr start)) ≠ target.2 := by
    intro target htarget step hpositive hle
    rw [host.disjointSumTwoInputState_rightFaceStep cell
      hhost hcell hostFirst hostSecond
      cellFirst cellSecond start step
      (fun earlier hpositive' hearlier =>
        hinputs earlier hpositive' (Nat.le_trans hearlier hle))]
    exact hextras target htarget step hpositive hle
  exact (state.joinFold_faceStep_iterate_eq_of_safeWalk
    hstate sites (finSumFinEquiv (Sum.inr start)) count hsafe).trans
      (host.disjointSumTwoInputState_rightFaceStep cell
        hhost hcell hostFirst hostSecond
        cellFirst cellSecond start count hinputs)

end MapCode
end Undec.Core.Holant.Source
