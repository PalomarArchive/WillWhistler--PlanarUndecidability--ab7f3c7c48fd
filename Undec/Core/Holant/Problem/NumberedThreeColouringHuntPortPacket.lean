module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSignalFreshness
public import Undec.Core.Holant.Source.PermutationFreshSwapFold

/-!
# The complete four-port grid packet

This is the compact combinatorial counterpart of the exact numeric
Hunt corner sites: south S/N, east E/W, then diagonal N/E. Every
endpoint is a physical side label of one valid cell, and no side is
used twice in the complete packet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket

open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHalfMatrixSignalFreshness
open Undec.Core.Holant.Source.Permutation

abbrev Port := (ℕ × ℕ) × Fin 4

def southPacket (n : ℕ) : List (Port × Port) :=
  (southJoins n).map fun pair => ((pair.1, 3), (pair.2, 1))

def eastPacket (n : ℕ) : List (Port × Port) :=
  (eastJoins n).map fun pair => ((pair.1, 2), (pair.2, 0))

def turnPacket (n : ℕ) : List (Port × Port) :=
  (diagonalTurns n).map fun pair => ((pair.1, 1), (pair.2, 2))

def fullPacket (n : ℕ) : List (Port × Port) :=
  southPacket n ++ eastPacket n ++ turnPacket n

private theorem flatPairs_perm_sides {α : Type*}
    (packet : List (α × α)) :
    (packet.flatMap fun pair => [pair.1, pair.2]).Perm
      (packet.map Prod.fst ++ packet.map Prod.snd) := by
  induction packet with
  | nil => simp
  | cons pair rest ih =>
      simp only [List.flatMap_cons, List.map_cons]
      change (pair.1 :: pair.2 ::
          (rest.flatMap fun p => [p.1, p.2])).Perm
        (pair.1 :: (rest.map Prod.fst ++
          pair.2 :: rest.map Prod.snd))
      apply List.Perm.cons
      have hfirst := List.Perm.cons pair.2 ih
      have hsecond : (pair.2 ::
          (rest.map Prod.fst ++ rest.map Prod.snd)).Perm
            (rest.map Prod.fst ++ pair.2 :: rest.map Prod.snd) := by
        simpa [List.cons_append, List.append_assoc] using
          (List.perm_append_comm (l₁ := [pair.2])
            (l₂ := rest.map Prod.fst)).append_right (rest.map Prod.snd)
      exact hfirst.trans hsecond

private theorem flatPairs_nodup_of_sides
    {α : Type*} (packet : List (α × α))
    (hside : (packet.map Prod.fst ++ packet.map Prod.snd).Nodup) :
    (packet.flatMap fun pair => [pair.1, pair.2]).Nodup :=
  (flatPairs_perm_sides packet).nodup_iff.mpr hside

private theorem pairwise_fresh_of_flat_nodup
    {α : Type*} (packet : List (α × α))
    (hflat : (packet.flatMap fun pair => [pair.1, pair.2]).Nodup) :
    packet.Pairwise FreshPair := by
  induction packet with
  | nil => simp
  | cons head rest ih =>
      simp only [List.flatMap_cons, List.cons_append] at hflat
      have hhead := List.nodup_cons.mp hflat
      have hsecond := List.nodup_cons.mp hhead.2
      apply List.pairwise_cons.mpr
      constructor
      · intro later hlater
        have hfirst : later.1 ∈
            (rest.flatMap fun pair => [pair.1, pair.2]) := by
          exact List.mem_flatMap.mpr ⟨later, hlater, by simp⟩
        have hlast : later.2 ∈
            (rest.flatMap fun pair => [pair.1, pair.2]) := by
          exact List.mem_flatMap.mpr ⟨later, hlater, by simp⟩
        exact ⟨Ne.symm (by intro h; exact hhead.1 (h ▸ by simp [hfirst])),
          Ne.symm (by intro h; exact hsecond.1 (h ▸ hfirst)),
          Ne.symm (by intro h; exact hhead.1 (h ▸ by simp [hlast])),
          Ne.symm (by intro h; exact hsecond.1 (h ▸ hlast))⟩
      · exact ih hsecond.2

private theorem fullPacket_sources (n : ℕ) :
    (fullPacket n).map Prod.fst =
      southSourcePorts n ++ eastSourcePorts n ++
        diagonalNorthPorts n := by
  simp [fullPacket, southPacket, eastPacket, turnPacket,
    southSourcePorts, eastSourcePorts, diagonalNorthPorts,
    southCells, eastCells, diagonalCells,
    southJoins, eastJoins, diagonalTurns,
    List.map_append, List.map_map, Function.comp_def]

private theorem fullPacket_targets (n : ℕ) :
    (fullPacket n).map Prod.snd =
      southTargetPorts n ++ eastTargetPorts n ++
        diagonalEastPorts n := by
  simp [fullPacket, southPacket, eastPacket, turnPacket,
    southTargetPorts, eastTargetPorts, diagonalEastPorts,
    southCells, eastCells, diagonalCells,
    southJoins, eastJoins, diagonalTurns,
    List.map_append, List.map_map, Function.comp_def]

private theorem groupedPorts_perm (n : ℕ) :
    ((fullPacket n).map Prod.fst ++
      (fullPacket n).map Prod.snd).Perm
        (allSignalAndTurnPorts n) := by
  rw [fullPacket_sources, fullPacket_targets]
  unfold allSignalAndTurnPorts allSignalPorts
  classical
  rw [List.perm_iff_count]
  intro port
  simp only [List.count_append]
  omega

/-- The complete compact packet uses every cell side at most once,
including the diagonal-turn endpoints. -/
theorem fullPacket_endpoints_nodup (n : ℕ) :
    ((fullPacket n).flatMap fun pair => [pair.1, pair.2]).Nodup :=
  flatPairs_nodup_of_sides (fullPacket n)
    ((groupedPorts_perm n).nodup_iff.mpr
      (allSignalAndTurnPorts_nodup n))

/-- Hence every later target is fresh relative to every earlier
target, in the exact public south/east/turn order. -/
theorem fullPacket_pairwise_fresh (n : ℕ) :
    (fullPacket n).Pairwise FreshPair :=
  pairwise_fresh_of_flat_nodup (fullPacket n)
    (fullPacket_endpoints_nodup n)

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
