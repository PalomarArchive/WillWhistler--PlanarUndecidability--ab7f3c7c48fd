module

public import Undec.Core.Holant.Source.CombinatorialComponents
public import Undec.Core.Holant.Source.MapIsomorphism

/-!
# Connectivity transported by combinatorial-map isomorphisms

The executable connectivity predicate is defined by iterating finite
rotation/pairing closure.  This module proves that an explicit map
isomorphism transports every closure round, hence bounded reachability and
connectedness.  Together with the Euler-count invariance in
`Undec.Core.Holant.Source.MapIsomorphism`, this yields invariance of the connected
genus and plane-map predicates.

Component-count and total-genus transport are deliberately not claimed
here.  They require a separate bridge between least-numbered executable
component representatives and proof-side component quotients.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

namespace Isomorphism

/-- Mapping a reached set across a map isomorphism commutes with one
rotation/pairing closure round. -/
theorem reachRound_map
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (reached : Finset (Fin first.dartCount)) :
    Finset.map isomorphism.dartEquiv.toEmbedding
        (first.reachRound reached) =
      second.reachRound
        (Finset.map
          isomorphism.dartEquiv.toEmbedding reached) := by
  ext target
  simp only [reachRound, Finset.mem_map, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨source,
      (hsource | ⟨dart, hdart, hstep⟩),
      htarget⟩
    · exact Or.inl ⟨source, hsource, htarget⟩
    ·
      refine Or.inr
        ⟨isomorphism.dartEquiv dart,
          ⟨dart, hdart, rfl⟩, ?_⟩
      rcases hstep with hrotation | hpairing
      · left
        calc
          target =
              isomorphism.dartEquiv source :=
            htarget.symm
          _ = isomorphism.dartEquiv
                (first.rotation dart) := by
            rw [hrotation]
          _ = second.rotation
                (isomorphism.dartEquiv dart) :=
            isomorphism.rotation_commutes dart
      · right
        calc
          target =
              isomorphism.dartEquiv source :=
            htarget.symm
          _ = isomorphism.dartEquiv
                (first.pairing dart) := by
            rw [hpairing]
          _ = second.pairing
                (isomorphism.dartEquiv dart) :=
            isomorphism.pairing_commutes dart
  · rintro (⟨source, hsource, htarget⟩ |
      ⟨mappedDart,
        ⟨dart, hdart, hdartMap⟩,
        hstep⟩)
    · exact
        ⟨source, Or.inl hsource, htarget⟩
    · rcases hstep with hrotation | hpairing
      · refine
          ⟨first.rotation dart,
            Or.inr ⟨dart, hdart, Or.inl rfl⟩,
            ?_⟩
        calc
          isomorphism.dartEquiv
              (first.rotation dart) =
              second.rotation
                (isomorphism.dartEquiv dart) :=
            isomorphism.rotation_commutes dart
          _ = second.rotation mappedDart := by
            simpa using
              congrArg second.rotation hdartMap
          _ = target := hrotation.symm
      · refine
          ⟨first.pairing dart,
            Or.inr ⟨dart, hdart, Or.inr rfl⟩,
            ?_⟩
        calc
          isomorphism.dartEquiv
              (first.pairing dart) =
              second.pairing
                (isomorphism.dartEquiv dart) :=
            isomorphism.pairing_commutes dart
          _ = second.pairing mappedDart := by
            simpa using
              congrArg second.pairing hdartMap
          _ = target := hpairing.symm

/-- Mapping a reached set commutes with any number of closure rounds. -/
theorem iterate_reachRound_map
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (rounds : ℕ)
    (reached : Finset (Fin first.dartCount)) :
    Finset.map isomorphism.dartEquiv.toEmbedding
        ((first.reachRound^[rounds]) reached) =
      (second.reachRound^[rounds])
        (Finset.map
          isomorphism.dartEquiv.toEmbedding reached) := by
  induction rounds generalizing reached with
  | zero =>
      rfl
  | succ rounds inductionHypothesis =>
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        isomorphism.reachRound_map,
        inductionHypothesis]

/-- A map isomorphism transports the bounded reachable set exactly. -/
theorem mem_reachableFrom_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (start target : Fin first.dartCount) :
    target ∈ first.reachableFrom start ↔
      isomorphism.dartEquiv target ∈
        second.reachableFrom
          (isomorphism.dartEquiv start) := by
  unfold reachableFrom
  have hrounds :
      first.dartCount = second.dartCount :=
    isomorphism.dartCount_eq
  have hmap :=
    isomorphism.iterate_reachRound_map
      first.dartCount {start}
  have hmap' :
      Finset.map isomorphism.dartEquiv.toEmbedding
          ((first.reachRound^[first.dartCount])
            {start}) =
        (second.reachRound^[first.dartCount])
          {isomorphism.dartEquiv start} := by
    simpa using hmap
  let mappedStart :
      Finset (Fin second.dartCount) :=
    {isomorphism.dartEquiv start}
  have hiterations :
      (second.reachRound^[first.dartCount])
          mappedStart =
        (second.reachRound^[second.dartCount])
          mappedStart :=
    congrArg
      (fun rounds =>
        (second.reachRound^[rounds]) mappedStart)
      hrounds
  change
    target ∈
        (first.reachRound^[first.dartCount]) {start} ↔
      isomorphism.dartEquiv target ∈
        (second.reachRound^[second.dartCount])
          mappedStart
  constructor
  · intro htarget
    have hmapped :
        isomorphism.dartEquiv target ∈
          Finset.map
            isomorphism.dartEquiv.toEmbedding
            ((first.reachRound^[first.dartCount])
              {start}) := by
      exact Finset.mem_map.mpr
        ⟨target, htarget, rfl⟩
    rw [hmap', hiterations] at hmapped
    exact hmapped
  · intro hmapped
    rw [← hiterations, ← hmap'] at hmapped
    obtain ⟨source, hsource, hequal⟩ :=
      Finset.mem_map.mp hmapped
    have : source = target :=
      isomorphism.dartEquiv.injective hequal
    simpa [this] using hsource

/-- Effective connectedness transports forward across a map
isomorphism. -/
theorem connected
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hconnected : first.Connected) :
    second.Connected := by
  intro start target
  let sourceStart :=
    isomorphism.dartEquiv.symm start
  let sourceTarget :=
    isomorphism.dartEquiv.symm target
  have hsource :
      sourceTarget ∈
        first.reachableFrom sourceStart :=
    hconnected sourceStart sourceTarget
  have htransport :=
    (isomorphism.mem_reachableFrom_iff
      sourceStart sourceTarget).mp hsource
  simpa [sourceStart, sourceTarget] using htransport

/-- Effective connectedness is invariant under map isomorphism. -/
theorem connected_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.Connected ↔ second.Connected :=
  ⟨isomorphism.connected,
    isomorphism.symm.connected⟩

/-- Connected-surface genus transports forward across a map
isomorphism. -/
theorem hasGenus
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    {genus : ℕ}
    (hgenus : first.HasGenus genus) :
    second.HasGenus genus := by
  rcases hgenus with
    ⟨hwell, hnonempty, hconnected, heuler⟩
  have hsecondWell := isomorphism.wellFormed hwell
  refine
    ⟨hsecondWell, ?_,
      isomorphism.connected hconnected, ?_⟩
  · rw [← isomorphism.dartCount_eq]
    exact hnonempty
  · rw [← isomorphism.eulerCharacteristic_eq
      hwell hsecondWell]
    exact heuler

/-- Connected-surface genus is invariant under map isomorphism. -/
theorem hasGenus_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (genus : ℕ) :
    first.HasGenus genus ↔ second.HasGenus genus :=
  ⟨isomorphism.hasGenus,
    isomorphism.symm.hasGenus⟩

/-- The connected plane-map predicate is invariant under map
isomorphism. -/
theorem isPlane_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.IsPlane ↔ second.IsPlane := by
  rw [first.isPlane_iff_hasGenus_zero,
    second.isPlane_iff_hasGenus_zero]
  exact isomorphism.hasGenus_iff 0

end Isomorphism

end Undec.Core.Holant.Source.MapCode
