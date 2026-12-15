module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDecode

/-!
# The five-port clause relation for arbitrary vertex colours

Only two anchor colours and three signal colours are exposed on the
outer face. A proper colouring forces the hidden third anchor and all
five private vertices. The relation below starts from an arbitrary
vertex-colour table, so it can be used after the clause cell is joined
to an ambient graph, rather than only for the canonical extension.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The two exposed anchors and three signals have their specified
colours relative to one global frame. -/
def oneInThreeClauseFivePortsMatch
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (colour : Fin 11 → Fin 3) : Prop :=
  colour 0 = frame 0 ∧
  colour 1 = frame 1 ∧
  colour 3 = frame (boolSignalColour (bits 0)) ∧
  colour 4 = frame (boolSignalColour (bits 1)) ∧
  colour 5 = frame (boolSignalColour (bits 2))

instance (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (colour : Fin 11 → Fin 3) :
    Decidable (oneInThreeClauseFivePortsMatch frame bits colour) := by
  unfold oneInThreeClauseFivePortsMatch
  infer_instance

/-- Recover the five private colours in canonical frame coordinates. -/
def oneInThreeClausePrivateOf
    (frame : Equiv.Perm (Fin 3))
    (colour : Fin 11 → Fin 3) : Fin 5 → Fin 3 :=
  fun index => frame.symm (colour ⟨index.val + 6, by omega⟩)

/-- Any permutation of three colours sends canonical `true` to the
unique third colour relative to its `false` and `reference` images. -/
theorem oneInThreeFrame_true_eq_third
    (frame : Equiv.Perm (Fin 3)) :
    frame 2 = thirdColour (frame 0) (frame 1) := by
  apply thirdColour_unique
  · exact frame.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  · exact frame.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  · exact frame.injective.ne (by decide : (2 : Fin 3) ≠ 1)

/-- Five exposed colours and the recovered private word determine the
entire eleven-vertex colour table once the third anchor is fixed. -/
theorem oneInThreeClauseColour_reconstruct
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) (colour : Fin 11 → Fin 3)
    (hports : oneInThreeClauseFivePortsMatch frame bits colour)
    (hthird : colour 2 = frame 2) :
    colour = fun vertex => frame
      (oneInThreeClauseColour bits
        (oneInThreeClausePrivateOf frame colour) vertex) := by
  rcases hports with ⟨hfalse, href, hx, hy, hz⟩
  funext vertex
  fin_cases vertex <;>
    simp [oneInThreeClauseColour, oneInThreeClausePrivateOf,
      hfalse, href, hthird, hx, hy, hz]

/-- Exact arbitrary-table boundary relation. The hidden third anchor
is forced, and every satisfying input has one private extension. -/
theorem oneInThreeClause_edges_iff_fivePorts
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) (colour : Fin 11 → Fin 3)
    (hports : oneInThreeClauseFivePortsMatch frame bits colour) :
    oneInThreeClauseEdgesProper colour ↔
      colour 2 = frame 2 ∧
        OneInThree (bits 0) (bits 1) (bits 2) ∧
          oneInThreeClausePrivateOf frame colour =
            oneInThreeClausePrivate bits := by
  constructor
  · intro hproper
    have hthird : colour 2 = frame 2 := by
      have hforced := oneInThreeClause_trueAnchor_forced
        colour hproper
      rw [hports.1, hports.2.1] at hforced
      rwa [← oneInThreeFrame_true_eq_third frame] at hforced
    have htable := oneInThreeClauseColour_reconstruct
      frame bits colour hports hthird
    rw [htable] at hproper
    have hfull : ProperThreeColouring oneInThreeClauseCode
        (fun dart => frame
          (oneInThreeClauseColour bits
            (oneInThreeClausePrivateOf frame colour)
            (oneInThreeClauseVertex dart))) :=
      (oneInThreeClause_proper_iff_edges _).2 hproper
    exact ⟨hthird,
      (oneInThreeClause_frame_proper_iff frame bits
        (oneInThreeClausePrivateOf frame colour)).1 hfull⟩
  · rintro ⟨hthird, hbits, hprivate⟩
    have htable := oneInThreeClauseColour_reconstruct
      frame bits colour hports hthird
    rw [htable]
    exact (oneInThreeClause_proper_iff_edges _).1
      ((oneInThreeClause_frame_proper_iff frame bits
        (oneInThreeClausePrivateOf frame colour)).2
          ⟨hbits, hprivate⟩)

/-- The literal eleven-vertex extension of a Boolean port triple. -/
def oneInThreeClauseCanonicalColour
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    Fin 11 → Fin 3 :=
  fun vertex => frame
    (oneInThreeClauseColour bits
      (oneInThreeClausePrivate bits) vertex)

theorem oneInThreeClauseCanonicalColour_ports
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    oneInThreeClauseFivePortsMatch frame bits
      (oneInThreeClauseCanonicalColour frame bits) := by
  simp [oneInThreeClauseFivePortsMatch,
    oneInThreeClauseCanonicalColour, oneInThreeClauseColour]

theorem oneInThreeClauseCanonicalColour_edges
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (hbits : OneInThree (bits 0) (bits 1) (bits 2)) :
    oneInThreeClauseEdgesProper
      (oneInThreeClauseCanonicalColour frame bits) := by
  apply (oneInThreeClause_proper_iff_edges _).1
  exact (oneInThreeClause_frame_proper_iff frame bits
    (oneInThreeClausePrivate bits)).2 ⟨hbits, rfl⟩

/-- For any supplied global frame, exactly one complete local
colouring extends a satisfying five-port assignment. -/
theorem oneInThreeClause_unique_fivePort_extension
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (hbits : OneInThree (bits 0) (bits 1) (bits 2)) :
    ∃! colour : Fin 11 → Fin 3,
      oneInThreeClauseFivePortsMatch frame bits colour ∧
        oneInThreeClauseEdgesProper colour := by
  refine ⟨oneInThreeClauseCanonicalColour frame bits,
    ⟨oneInThreeClauseCanonicalColour_ports frame bits,
      oneInThreeClauseCanonicalColour_edges frame bits hbits⟩,
    ?_⟩
  intro colour ⟨hports, hproper⟩
  obtain ⟨hthird, _, hprivate⟩ :=
    (oneInThreeClause_edges_iff_fivePorts
      frame bits colour hports).1 hproper
  calc
    colour = fun vertex => frame
        (oneInThreeClauseColour bits
          (oneInThreeClausePrivateOf frame colour) vertex) :=
      oneInThreeClauseColour_reconstruct frame bits colour hports hthird
    _ = oneInThreeClauseCanonicalColour frame bits := by
      rw [hprivate]
      rfl

/-- The five-port clause has exactly zero or one complete vertex
colourings, with no hidden count factor. -/
theorem oneInThreeClause_fivePort_count
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    Fintype.card
        {colour : Fin 11 → Fin 3 //
          oneInThreeClauseFivePortsMatch frame bits colour ∧
            oneInThreeClauseEdgesProper colour} =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  by_cases hbits : OneInThree (bits 0) (bits 1) (bits 2)
  · simp only [ite_eq_left hbits]
    obtain ⟨canonical, hcanonical, hunique⟩ :=
      oneInThreeClause_unique_fivePort_extension frame bits hbits
    apply Finset.card_eq_one.mpr
    refine ⟨canonical, ?_⟩
    ext colour
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    exact ⟨fun h => hunique colour h,
      fun heq => heq ▸ hcanonical⟩
  · simp only [ite_eq_right hbits]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro colour hmember
    have hvalid := (Finset.mem_filter.mp hmember).2
    exact hbits
      ((oneInThreeClause_edges_iff_fivePorts
        frame bits colour hvalid.1).1 hvalid.2).2.1

/-- On the actual 34-dart plane map, proper colourings with prescribed
five ports are in bijection with the eleven-vertex colour tables. -/
def oneInThreeClauseFivePortColouringEquiv
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    {dartColour : Fin 34 → Fin 3 //
      ProperThreeColouring oneInThreeClauseCode dartColour ∧
        oneInThreeClauseFivePortsMatch frame bits
          (oneInThreeClauseDecode dartColour)} ≃
    {vertexColour : Fin 11 → Fin 3 //
      oneInThreeClauseFivePortsMatch frame bits vertexColour ∧
        oneInThreeClauseEdgesProper vertexColour} where
  toFun dartColour :=
    ⟨oneInThreeClauseDecode dartColour.val,
      ⟨dartColour.property.2,
        (oneInThreeClauseColouringEquiv
          ⟨dartColour.val, dartColour.property.1⟩).property⟩⟩
  invFun vertexColour :=
    ⟨fun dart => vertexColour.val (oneInThreeClauseVertex dart),
      ⟨(oneInThreeClause_proper_iff_edges _).2
          vertexColour.property.2,
        by simpa only [oneInThreeClauseDecode_encode] using
          vertexColour.property.1⟩⟩
  left_inv dartColour := by
    apply Subtype.ext
    exact oneInThreeClauseDecode_complete dartColour.val
      dartColour.property.1.1
  right_inv vertexColour := by
    apply Subtype.ext
    exact oneInThreeClauseDecode_encode vertexColour.val

/-- The fully official local plane-map colouring fiber has exact
factor one for a satisfying clause and zero otherwise. -/
theorem oneInThreeClause_dart_fivePort_count
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    Fintype.card
        {dartColour : Fin 34 → Fin 3 //
          ProperThreeColouring oneInThreeClauseCode dartColour ∧
            oneInThreeClauseFivePortsMatch frame bits
              (oneInThreeClauseDecode dartColour)} =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  rw [Fintype.card_congr
    (oneInThreeClauseFivePortColouringEquiv frame bits)]
  exact oneInThreeClause_fivePort_count frame bits

end Undec.Core.Holant.Problem
