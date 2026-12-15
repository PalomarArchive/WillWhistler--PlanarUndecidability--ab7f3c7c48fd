module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoinTrace
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumJoinAtFacePorts
public import Mathlib.Tactic

/-!
# Four-port physical cell attachment

The first face-port join attaches a standalone planar cell to a planar
host. Three further certified same-face joins identify the remaining
terminal pairs. The construction records the exact terminal meaning of
those later joins; the local cell's colouring fibre is a separate input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

def FourPortMatches
    (host cell : PlanarPottsInput)
    (hostPort : Fin 4 → Fin host.val.dartCount)
    (cellPort : Fin 4 → Fin cell.val.dartCount)
    (hostColour : Fin host.val.dartCount → Fin 3)
    (cellColour : Fin cell.val.dartCount → Fin 3) : Prop :=
  ∀ index : Fin 4,
    hostColour (hostPort index) = cellColour (cellPort index)

/-- One actual cross-component bridge and three actual within-component
face-port joins. The port law states exactly which host/cell terminals
the three trace instructions identify. -/
structure FourPortCellAttachment (host cell : PlanarPottsInput) where
  hostPort : Fin 4 → Fin host.val.dartCount
  cellPort : Fin 4 → Fin cell.val.dartCount
  trace : FacePortJoinTrace 3 (host.val.dartCount + cell.val.dartCount)
  start : trace.stage 0 =
    joinDisjointPlanarPottsInputAtFacePorts host cell
      (hostPort 0) (cellPort 0)
  remainingPort : ∀ colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3,
    (∀ index (hindex : index < 3),
      trace.portEquality index hindex colour) ↔
      let pair := disjointSumColourEquiv host.val cell.val (Fin 3) colour
      ∀ index : Fin 3,
        pair.1 (hostPort index.succ) = pair.2 (cellPort index.succ)

namespace FourPortCellAttachment

private theorem proper_cast_eq_of_input_eq
    (dartCount : ℕ) (first second : PlanarPottsInput)
    (hfirst : first.val.dartCount = dartCount)
    (hsecond : second.val.dartCount = dartCount)
    (heq : first = second) (colour : Fin dartCount → Fin 3) :
    ProperThreeColouring first.val
        (fun dart => colour (Fin.cast hfirst dart)) ↔
      ProperThreeColouring second.val
        (fun dart => colour (Fin.cast hsecond dart)) := by
  subst second
  have hproof : hfirst = hsecond := Subsingleton.elim _ _
  subst hsecond
  rfl

def finalInput {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell) : PlanarPottsInput :=
  data.trace.stage 3

private theorem initial_colour_iff
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3) :
    let pair := disjointSumColourEquiv host.val cell.val (Fin 3) colour
    ProperThreeColouring (data.trace.stage 0).val
        (data.trace.colourAt 0 colour) ↔
      ProperThreeColouring host.val pair.1 ∧
        ProperThreeColouring cell.val pair.2 ∧
        pair.1 (data.hostPort 0) = pair.2 (data.cellPort 0) := by
  let first := joinDisjointPlanarPottsInputAtFacePorts host cell
    (data.hostPort 0) (data.cellPort 0)
  have hfirstCount : first.val.dartCount =
      host.val.dartCount + cell.val.dartCount := rfl
  have hsame :
      ProperThreeColouring (data.trace.stage 0).val
          (data.trace.colourAt 0 colour) ↔
        ProperThreeColouring first.val colour := by
    exact proper_cast_eq_of_input_eq _ (data.trace.stage 0)
      first (data.trace.size 0) hfirstCount data.start colour
  rw [hsame]
  exact properThreeColouring_joinDisjointAtFacePorts_iff
    host cell (data.hostPort 0) (data.cellPort 0) colour

/-- The full physical map accepts exactly proper host/cell colourings
with the four explicit terminal equalities. -/
theorem proper_final_iff
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3) :
    let pair := disjointSumColourEquiv host.val cell.val (Fin 3) colour
    ProperThreeColouring data.finalInput.val
        (data.trace.colourAt 3 colour) ↔
      ProperThreeColouring host.val pair.1 ∧
        ProperThreeColouring cell.val pair.2 ∧
        FourPortMatches host cell data.hostPort data.cellPort pair.1 pair.2 := by
  let pair := disjointSumColourEquiv host.val cell.val (Fin 3) colour
  have hprefix := data.trace.proper_prefix 3 (by omega) colour
  have hinitial := data.initial_colour_iff colour
  change ProperThreeColouring (data.trace.stage 0).val
      (data.trace.colourAt 0 colour) ↔
      ProperThreeColouring host.val pair.1 ∧
        ProperThreeColouring cell.val pair.2 ∧
        pair.1 (data.hostPort 0) = pair.2 (data.cellPort 0) at hinitial
  have hprior :
      (∀ earlier (hearlier : earlier < 3), earlier < 3 →
        data.trace.portEquality earlier hearlier colour) ↔
      (∀ earlier (hearlier : earlier < 3),
        data.trace.portEquality earlier hearlier colour) := by
    constructor
    · intro h earlier hearlier
      exact h earlier hearlier hearlier
    · intro h earlier hearlier _
      exact h earlier hearlier
  change ProperThreeColouring (data.trace.stage 3).val
      (data.trace.colourAt 3 colour) ↔ _
  rw [hprefix, hinitial, hprior]
  have hrest := data.remainingPort colour
  change (∀ earlier (hearlier : earlier < 3),
      data.trace.portEquality earlier hearlier colour) ↔
    (∀ index : Fin 3,
      pair.1 (data.hostPort index.succ) =
        pair.2 (data.cellPort index.succ)) at hrest
  rw [hrest]
  simp only [FourPortMatches]
  constructor
  · rintro ⟨⟨hhost, hcell, hzero⟩, hrest⟩
    refine ⟨hhost, hcell, ?_⟩
    intro index
    fin_cases index
    · exact hzero
    · exact hrest 0
    · exact hrest 1
    · exact hrest 2
  · rintro ⟨hhost, hcell, hall⟩
    refine ⟨⟨hhost, hcell, hall 0⟩, ?_⟩
    intro index
    exact hall index.succ

/-- All four physical joins contribute only terminal equalities. After
splitting the numbered disjoint sum, the complete count is a pair sum
over independently proper host and cell colourings. -/
theorem count_final_pair
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell) :
    planarThreeColouringCount data.finalInput =
      ∑ pair : (Fin host.val.dartCount → Fin 3) ×
          (Fin cell.val.dartCount → Fin 3),
        if ProperThreeColouring host.val pair.1 ∧
            ProperThreeColouring cell.val pair.2 ∧
            FourPortMatches host cell data.hostPort data.cellPort pair.1 pair.2
        then 1 else 0 := by
  classical
  let split := disjointSumColourEquiv host.val cell.val (Fin 3)
  change planarThreeColouringCount (data.trace.stage 3) = _
  rw [data.trace.count_final]
  calc
    (∑ colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3,
      if ProperThreeColouring (data.trace.stage 0).val
            (data.trace.colourAt 0 colour) ∧
          (∀ earlier (hearlier : earlier < 3),
            data.trace.portEquality earlier hearlier colour)
      then 1 else 0) =
        ∑ colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3,
          if ProperThreeColouring host.val (split colour).1 ∧
              ProperThreeColouring cell.val (split colour).2 ∧
              FourPortMatches host cell data.hostPort data.cellPort
                (split colour).1 (split colour).2
          then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro colour _
        have hprefix := data.trace.proper_prefix 3 (by omega) colour
        have hfinal := data.proper_final_iff colour
        have hprior :
            (∀ earlier (hearlier : earlier < 3), earlier < 3 →
              data.trace.portEquality earlier hearlier colour) ↔
            (∀ earlier (hearlier : earlier < 3),
              data.trace.portEquality earlier hearlier colour) := by
          constructor
          · intro h earlier hearlier
            exact h earlier hearlier hearlier
          · intro h earlier hearlier _
            exact h earlier hearlier
        have hiff :
            (ProperThreeColouring (data.trace.stage 0).val
              (data.trace.colourAt 0 colour) ∧
                ∀ earlier (hearlier : earlier < 3),
                  data.trace.portEquality earlier hearlier colour) ↔
              ProperThreeColouring host.val (split colour).1 ∧
                ProperThreeColouring cell.val (split colour).2 ∧
                FourPortMatches host cell data.hostPort data.cellPort
                  (split colour).1 (split colour).2 := by
          rw [← hprior]
          exact hprefix.symm.trans hfinal
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      convert (Equiv.sum_comp split.symm
        (fun colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3 =>
          if ProperThreeColouring host.val (split colour).1 ∧
              ProperThreeColouring cell.val (split colour).2 ∧
              FourPortMatches host cell data.hostPort data.cellPort
                (split colour).1 (split colour).2
          then (1 : ℕ) else 0)).symm using 1
      apply Finset.sum_congr rfl
      intro pair _
      simp [split]

/-- The cell's finite fibre over one fixed host colouring. The host
boundary is read at the four physical attachment ports. -/
def fixedCellFibre
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (hostColour : Fin host.val.dartCount → Fin 3) :=
  {cellColour : Fin cell.val.dartCount → Fin 3 //
    ProperThreeColouring cell.val cellColour ∧
      FourPortMatches host cell data.hostPort data.cellPort
        hostColour cellColour}

private theorem indicator_sum_eq_natCard
    {α : Type*} [Fintype α] (predicate : α → Prop)
    [DecidablePred predicate] :
    (∑ point : α, if predicate point then 1 else 0) =
      Nat.card {point : α // predicate point} := by
  letI : Fintype {point : α // predicate point} :=
    Subtype.fintype predicate
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]

/-- Summing out the physical cell leaves exactly its fixed-boundary
fibre cardinality for each proper host colouring. -/
theorem count_final_fibre
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell) :
    planarThreeColouringCount data.finalInput =
      ∑ hostColour : Fin host.val.dartCount → Fin 3,
        if ProperThreeColouring host.val hostColour then
          Nat.card (data.fixedCellFibre hostColour)
        else 0 := by
  classical
  rw [data.count_final_pair, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro hostColour _
  by_cases hproper : ProperThreeColouring host.val hostColour
  · simp only [hproper, true_and, ↓reduceIte]
    exact indicator_sum_eq_natCard
      (fun cellColour : Fin cell.val.dartCount → Fin 3 =>
        ProperThreeColouring cell.val cellColour ∧
          FourPortMatches host cell data.hostPort data.cellPort
            hostColour cellColour)
  · simp [hproper]

/-- Translate a local fixed-terminal cardinality law to the exact
fibre above one host colouring. The equality orientation is reversed
because the physical joins read host-to-cell colour equalities. -/
theorem fixedCellFibre_card_of_local
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (accepted : (Fin 4 → Fin 3) → Prop)
    [DecidablePred accepted]
    (hlocal : ∀ boundary : Fin 4 → Fin 3,
      Nat.card {cellColour : Fin cell.val.dartCount → Fin 3 //
        ProperThreeColouring cell.val cellColour ∧
          ∀ index : Fin 4,
            cellColour (data.cellPort index) = boundary index} =
        if accepted boundary then 2 else 0)
    (hostColour : Fin host.val.dartCount → Fin 3) :
    Nat.card (data.fixedCellFibre hostColour) =
      if accepted (fun index => hostColour (data.hostPort index)) then
        2 else 0 := by
  let boundary : Fin 4 → Fin 3 :=
    fun index => hostColour (data.hostPort index)
  have hcongr :
      Nat.card (data.fixedCellFibre hostColour) =
        Nat.card {cellColour : Fin cell.val.dartCount → Fin 3 //
          ProperThreeColouring cell.val cellColour ∧
            ∀ index : Fin 4,
              cellColour (data.cellPort index) = boundary index} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro cellColour
    constructor
    · rintro ⟨hproper, hmatch⟩
      exact ⟨hproper, fun index => (hmatch index).symm⟩
    · rintro ⟨hproper, hmatch⟩
      exact ⟨hproper, fun index => (hmatch index).symm⟩
  rw [hcongr]
  exact hlocal boundary

/-- Without assuming the host already satisfies the crossing relation,
the cell contributes factor two to precisely the accepted host
colourings. This is the interface for a semantic grid count that tracks
open-wire boundary constraints across stages. -/
theorem count_final_two_filtered
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (accepted : (Fin 4 → Fin 3) → Prop)
    [DecidablePred accepted]
    (hlocal : ∀ boundary : Fin 4 → Fin 3,
      Nat.card {cellColour : Fin cell.val.dartCount → Fin 3 //
        ProperThreeColouring cell.val cellColour ∧
          ∀ index : Fin 4,
            cellColour (data.cellPort index) = boundary index} =
        if accepted boundary then 2 else 0) :
    planarThreeColouringCount data.finalInput =
      2 * ∑ hostColour : Fin host.val.dartCount → Fin 3,
        if ProperThreeColouring host.val hostColour ∧
            accepted (fun index => hostColour (data.hostPort index))
        then 1 else 0 := by
  classical
  rw [data.count_final_fibre]
  calc
    (∑ hostColour : Fin host.val.dartCount → Fin 3,
      if ProperThreeColouring host.val hostColour then
        Nat.card (data.fixedCellFibre hostColour) else 0) =
      ∑ hostColour : Fin host.val.dartCount → Fin 3,
        2 * (if ProperThreeColouring host.val hostColour ∧
            accepted (fun index => hostColour (data.hostPort index))
          then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro hostColour _
          rw [data.fixedCellFibre_card_of_local accepted hlocal hostColour]
          by_cases hp : ProperThreeColouring host.val hostColour
          · simp [hp]
          · simp [hp]
    _ = 2 * ∑ hostColour : Fin host.val.dartCount → Fin 3,
        if ProperThreeColouring host.val hostColour ∧
            accepted (fun index => hostColour (data.hostPort index))
        then 1 else 0 := by
          rw [Finset.mul_sum]

/-- A factor-two fixed-boundary cell doubles the host count when every
proper host colouring satisfies the cell's terminal relation. The
marked-edge requirement can be included in `accepted`. -/
theorem count_final_two_of_local_fibre
    {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell)
    (accepted : (Fin 4 → Fin 3) → Prop)
    [DecidablePred accepted]
    (hlocal : ∀ boundary : Fin 4 → Fin 3,
      Nat.card {cellColour : Fin cell.val.dartCount → Fin 3 //
        ProperThreeColouring cell.val cellColour ∧
          ∀ index : Fin 4,
            cellColour (data.cellPort index) = boundary index} =
        if accepted boundary then 2 else 0)
    (hhost : ∀ hostColour,
      ProperThreeColouring host.val hostColour →
        accepted (fun index => hostColour (data.hostPort index))) :
    planarThreeColouringCount data.finalInput =
      2 * planarThreeColouringCount host := by
  classical
  have hfibre (hostColour : Fin host.val.dartCount → Fin 3) :
      Nat.card (data.fixedCellFibre hostColour) =
        if accepted (fun index => hostColour (data.hostPort index)) then
          2 else 0 :=
    data.fixedCellFibre_card_of_local accepted hlocal hostColour
  rw [data.count_final_fibre]
  unfold planarThreeColouringCount
  calc
    (∑ hostColour : Fin host.val.dartCount → Fin 3,
      if ProperThreeColouring host.val hostColour then
        Nat.card (data.fixedCellFibre hostColour) else 0) =
      ∑ hostColour : Fin host.val.dartCount → Fin 3,
        2 * (if ProperThreeColouring host.val hostColour then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro hostColour _
          by_cases hp : ProperThreeColouring host.val hostColour
          · simp only [ite_eq_left hp]
            rw [hfibre hostColour, ite_eq_left (hhost hostColour hp)]
          · simp [hp]
    _ = 2 * (∑ hostColour : Fin host.val.dartCount → Fin 3,
        if ProperThreeColouring host.val hostColour then 1 else 0) := by
          rw [Finset.mul_sum]

end FourPortCellAttachment

/-- The exact terminal relation of an unmarked or marked weak
crossover. The marked version also requires the original source edge
between the two input signals to be properly coloured. -/
def crossingBoundaryAccepted
    (marked : Bool) (boundary : Fin 4 → Fin 3) : Prop :=
  boundary 0 = boundary 2 ∧
    boundary 1 = boundary 3 ∧
      (marked = true → boundary 0 ≠ boundary 1)

/-- A physical list of certified cell attachments with the local 2/0
Hunt boundary law. No assumption is made that all old proper host
colourings satisfy the next cell's crossing or marked-edge condition. -/
structure FourPortFilteredCellSchedule
    (requests : List ((ℕ × ℕ) × Bool)) where
  stage : ℕ → PlanarPottsInput
  cell : Fin requests.length → PlanarPottsInput
  attachment : ∀ index : Fin requests.length,
    FourPortCellAttachment (stage index.val) (cell index)
  next : ∀ index : Fin requests.length,
    (attachment index).finalInput = stage (index.val + 1)
  localFibre : ∀ (index : Fin requests.length)
      (boundary : Fin 4 → Fin 3),
    Nat.card {cellColour : Fin (cell index).val.dartCount → Fin 3 //
      ProperThreeColouring (cell index).val cellColour ∧
        ∀ port : Fin 4,
          cellColour ((attachment index).cellPort port) = boundary port} =
      if crossingBoundaryAccepted requests[index].2 boundary then 2 else 0

namespace FourPortFilteredCellSchedule

/-- The old host count after imposing the exact four-port relation
required by the next physical cell. For a marked cell this retains the
source-edge inequality as a predicate on the old host boundary. -/
noncomputable def acceptedHostCount
    {requests : List ((ℕ × ℕ) × Bool)}
    (data : FourPortFilteredCellSchedule requests)
    (index : Fin requests.length) : ℕ := by
  classical
  exact ∑ hostColour : Fin (data.stage index.val).val.dartCount → Fin 3,
    if ProperThreeColouring (data.stage index.val).val hostColour ∧
        crossingBoundaryAccepted requests[index].2
          (fun port => hostColour ((data.attachment index).hostPort port))
    then 1 else 0

/-- Filtered recurrence on the actual growing planar maps. It does not
replace the accepted host count by the unrestricted old count. -/
theorem step_count_filtered
    {requests : List ((ℕ × ℕ) × Bool)}
    (data : FourPortFilteredCellSchedule requests)
    (index : Fin requests.length) :
    planarThreeColouringCount (data.stage (index.val + 1)) =
      2 * data.acceptedHostCount index := by
  classical
  have h := (data.attachment index).count_final_two_filtered
    (crossingBoundaryAccepted requests[index].2)
    (data.localFibre index)
  rw [data.next index] at h
  exact h

end FourPortFilteredCellSchedule

/-- One scheduled physical cell per lower-triangular request. The
attachment supplies the actual planar first join and three face joins;
`localFibre` is precisely the remaining 2/0 theorem for the supplied
unmarked or marked cell; `hostAccepted` records the crossing and marked
edge conditions on every old proper host colouring. -/
structure FourPortCellSchedule
    (requests : List ((ℕ × ℕ) × Bool)) where
  stage : ℕ → PlanarPottsInput
  cell : Fin requests.length → PlanarPottsInput
  attachment : ∀ index : Fin requests.length,
    FourPortCellAttachment (stage index.val) (cell index)
  next : ∀ index : Fin requests.length,
    (attachment index).finalInput = stage (index.val + 1)
  localFibre : ∀ (index : Fin requests.length)
      (boundary : Fin 4 → Fin 3),
    Nat.card {cellColour : Fin (cell index).val.dartCount → Fin 3 //
      ProperThreeColouring (cell index).val cellColour ∧
        ∀ port : Fin 4,
          cellColour ((attachment index).cellPort port) = boundary port} =
      if crossingBoundaryAccepted requests[index].2 boundary then 2 else 0
  hostAccepted : ∀ (index : Fin requests.length)
      (hostColour : Fin (stage index.val).val.dartCount → Fin 3),
    ProperThreeColouring (stage index.val).val hostColour →
      crossingBoundaryAccepted requests[index].2
        (fun port => hostColour ((attachment index).hostPort port))

namespace FourPortCellSchedule

/-- Exactly one physical cell doubles the proper-colouring count under
the stated terminal and marked-edge resource hypotheses. -/
theorem step_count
    {requests : List ((ℕ × ℕ) × Bool)}
    (data : FourPortCellSchedule requests)
    (index : Fin requests.length) :
    planarThreeColouringCount (data.stage (index.val + 1)) =
      2 * planarThreeColouringCount (data.stage index.val) := by
  classical
  have h := (data.attachment index).count_final_two_of_local_fibre
    (crossingBoundaryAccepted requests[index].2)
    (data.localFibre index)
    (data.hostAccepted index)
  rw [data.next index] at h
  exact h

/-- A sequence of physically certified factor-two cells contributes
one binary power for every actual request, including marked cells. -/
theorem count_prefix
    {requests : List ((ℕ × ℕ) × Bool)}
    (data : FourPortCellSchedule requests)
    (k : ℕ) (hk : k ≤ requests.length) :
    planarThreeColouringCount (data.stage k) =
      2 ^ k * planarThreeColouringCount (data.stage 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      let index : Fin requests.length :=
        ⟨k, Nat.lt_of_succ_le hk⟩
      calc
        planarThreeColouringCount (data.stage (k + 1)) =
            2 * planarThreeColouringCount (data.stage k) :=
          data.step_count index
        _ = 2 * (2 ^ k *
            planarThreeColouringCount (data.stage 0)) := by
          rw [ih (Nat.le_of_lt index.isLt)]
        _ = 2 ^ (k + 1) *
            planarThreeColouringCount (data.stage 0) := by
          rw [pow_succ]
          ac_rfl

theorem count_final
    {requests : List ((ℕ × ℕ) × Bool)}
    (data : FourPortCellSchedule requests) :
    planarThreeColouringCount (data.stage requests.length) =
      2 ^ requests.length * planarThreeColouringCount (data.stage 0) :=
  data.count_prefix requests.length le_rfl

end FourPortCellSchedule

end Undec.Core.Holant.Problem
