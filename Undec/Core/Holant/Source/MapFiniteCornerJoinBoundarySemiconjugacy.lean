module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinPredicateInvariant

/-!
# Boundary face successors under a corner join

A finite boundary walk can be represented on a smaller carrier and
embedded in the full map's darts. A corner join swaps exactly two face
successor outputs. When both targets lie in the embedded boundary,
the induced boundary successor is the corresponding target swap.
This is the transport step for a compact grid-boundary invariant.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open scoped Classical

private theorem swap_embedding
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (embed : α → β) (hinjective : Function.Injective embed)
    (first second point : α) :
    Equiv.swap (embed first) (embed second) (embed point) =
      embed (Equiv.swap first second point) := by
  by_cases hfirst : point = first
  · subst point
    simp
  by_cases hsecond : point = second
  · subst point
    simp
  have hfirstEmbed : embed point ≠ embed first := by
    intro h
    exact hfirst (hinjective h)
  have hsecondEmbed : embed point ≠ embed second := by
    intro h
    exact hsecond (hinjective h)
  rw [Equiv.swap_apply_of_ne_of_ne hfirstEmbed hsecondEmbed,
    Equiv.swap_apply_of_ne_of_ne hfirst hsecond]

namespace FixedDartMap

/-- On the fixed numbered carrier, a corner join swaps precisely the
two current rotation targets in the face-step output. -/
theorem join_faceStep
    {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) (dart : Fin n) :
    (state.join site).faceStep dart =
      Equiv.swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) (state.faceStep dart) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  rfl

/-- One physical join updates an embedded boundary walk by a swap on
the smaller boundary carrier. -/
theorem join_boundaryFaceStep
    {n : ℕ} {α : Type*} [DecidableEq α]
    (state : FixedDartMap n)
    (embed : α → Fin n) (hinjective : Function.Injective embed)
    (step : α → α)
    (hstep : ∀ point,
      state.faceStep (embed point) = embed (step point))
    (site : Fin n × Fin n) (first second : α)
    (hfirst : state.rotationTarget site.1 = embed first)
    (hsecond : state.rotationTarget site.2 = embed second) :
    ∀ point,
      (state.join site).faceStep (embed point) =
        embed (Equiv.swap first second (step point)) := by
  intro point
  rw [state.join_faceStep site (embed point),
    hfirst, hsecond, hstep]
  exact swap_embedding embed hinjective first second (step point)

/-- A labeled packet records the two boundary points selected by
each join at its actual evolving state. -/
def LabeledBoundaryJoinSchedule
    {n : ℕ} {α : Type*}
    (embed : α → Fin n) (state : FixedDartMap n) :
    List ((Fin n × Fin n) × (α × α)) → Prop
  | [] => True
  | entry :: rest =>
      state.rotationTarget entry.1.1 = embed entry.2.1 ∧
      state.rotationTarget entry.1.2 = embed entry.2.2 ∧
      LabeledBoundaryJoinSchedule embed (state.join entry.1) rest

def boundaryStepFold
    {n : ℕ} {α : Type*} [DecidableEq α]
    (step : α → α)
    (packet : List ((Fin n × Fin n) × (α × α))) : α → α :=
  packet.foldl (fun current entry point =>
    Equiv.swap entry.2.1 entry.2.2 (current point)) step

/-- A labeled physical packet acts on an embedded boundary walk by
the corresponding finite list of boundary-target swaps. -/
theorem joinFold_labeledBoundaryFaceStep
    {n : ℕ} {α : Type*} [DecidableEq α]
    (state : FixedDartMap n)
    (embed : α → Fin n) (hinjective : Function.Injective embed)
    (step : α → α)
    (hstep : ∀ point,
      state.faceStep (embed point) = embed (step point))
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hpacket : LabeledBoundaryJoinSchedule embed state packet) :
    ∀ point,
      (state.joinFold (packet.map Prod.fst)).faceStep (embed point) =
        embed (boundaryStepFold step packet point) := by
  induction packet generalizing state step with
  | nil =>
      simpa only [List.map_nil, joinFold, List.foldl_nil,
        boundaryStepFold] using hstep
  | cons entry rest ih =>
      rcases hpacket with ⟨hfirst, hsecond, hrest⟩
      have hnext := state.join_boundaryFaceStep embed hinjective
        step hstep entry.1 entry.2.1 entry.2.2 hfirst hsecond
      change ∀ point,
        ((state.join entry.1).joinFold
          (rest.map Prod.fst)).faceStep (embed point) =
          embed (boundaryStepFold
            (fun point => Equiv.swap entry.2.1 entry.2.2 (step point))
              rest point)
      exact ih (state.join entry.1)
        (fun point => Equiv.swap entry.2.1 entry.2.2 (step point))
        hnext hrest

/-- Any finite walk in the compact boundary permutation is a
same-face certificate in the full map after the labeled physical
packet. The full map can contain arbitrarily many other darts and
faces outside the embedded boundary. -/
theorem joinFold_sameFace_of_boundaryWalk
    {n : ℕ} {α : Type*} [DecidableEq α]
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (embed : α → Fin n) (hinjective : Function.Injective embed)
    (step : α → α)
    (hstep : ∀ point,
      state.faceStep (embed point) = embed (step point))
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hpacket : LabeledBoundaryJoinSchedule embed state packet)
    (first second : α) (count : ℕ)
    (hwalk : ((boundaryStepFold step packet)^[count]) first = second) :
    let final := state.joinFold (packet.map Prod.fst)
    (final.val.facePermutation
      (state.joinFold_wellFormed hwell (packet.map Prod.fst))).SameCycle
        (Fin.cast final.property.symm (embed first))
        (Fin.cast final.property.symm (embed second)) := by
  let final := state.joinFold (packet.map Prod.fst)
  let boundary := boundaryStepFold step packet
  have hsemiconjugacy :=
    state.joinFold_labeledBoundaryFaceStep embed hinjective
      step hstep packet hpacket
  have hiterate : ∀ k point,
      (final.faceStep^[k]) (embed point) =
        embed ((boundary^[k]) point) := by
    intro k
    induction k with
    | zero => intro point; rfl
    | succ k ih =>
        intro point
        rw [Function.iterate_succ_apply', ih,
          hsemiconjugacy, Function.iterate_succ_apply']
  have hfull : (final.faceStep^[count]) (embed first) =
      embed second := by
    rw [hiterate, hwalk]
  have hstepCode := final.faceStep_iterate count (embed first)
  rw [hstepCode] at hfull
  have hcode : (final.val.faceRotation^[count])
      (Fin.cast final.property.symm (embed first)) =
        Fin.cast final.property.symm (embed second) := by
    apply Fin.ext
    have h := congrArg Fin.val hfull
    simpa only [Fin.val_cast] using h
  exact final.val.sameFace_of_faceRotation_iterate
    (state.joinFold_wellFormed hwell (packet.map Prod.fst))
    count (Fin.cast final.property.symm (embed first))
      (Fin.cast final.property.symm (embed second)) hcode

end FixedDartMap
end Undec.Core.Holant.Source
