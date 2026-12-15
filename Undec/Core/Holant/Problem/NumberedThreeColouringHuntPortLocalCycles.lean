module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
public import Undec.Core.Holant.Source.PermutationSmallCycleClosed

/-!
# Literal square and diagonal cycles in the complete Hunt port fold

All join endpoints are fresh, so the final face successor at a used
port is determined by its unique south, east, or diagonal-turn pair.
The following identities exhibit every interior square as a closed
four-port face cycle and every diagonal bend as a closed three-port
face cycle. These are exact identities of the complete packet's
permutation, valid for every grid width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket

open NumberedThreeColouringHalfMatrixGlueSchedule
open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

def initialPortReturn : Equiv.Perm Port :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

def finalPortReturn (n : ℕ) : Equiv.Perm Port :=
  swapFoldFrom initialPortReturn (fullPacket n)

private theorem southPacket_mem (n i j : ℕ)
    (hcell : j < i ∧ i + 1 < n) :
    ((((i, j), (3 : Fin 4)), ((i + 1, j), (1 : Fin 4)))) ∈
      fullPacket n := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr
    ⟨((i, j), (i + 1, j)),
      (southJoins_mem_iff n i j).mpr hcell, rfl⟩

private theorem eastPacket_mem (n i j : ℕ)
    (hcell : j + 1 < i ∧ i < n) :
    ((((i, j), (2 : Fin 4)), ((i, j + 1), (0 : Fin 4)))) ∈
      fullPacket n := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr
    ⟨((i, j), (i, j + 1)),
      (eastJoins_mem_iff n i j).mpr hcell, rfl⟩

private theorem turnPacket_mem (n i j : ℕ)
    (hcell : j + 1 = i ∧ i + 1 < n) :
    ((((i + 1, i), (1 : Fin 4)), ((i, j), (2 : Fin 4)))) ∈
      fullPacket n := by
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr
    ⟨((i + 1, i), (i, j)),
      (diagonalTurns_mem_iff n i j).mpr hcell, rfl⟩

/-- A south source S/N join sends the source's east face port to the
target's north port. -/
theorem finalPortReturn_south_source (n i j : ℕ)
    (hcell : j < i ∧ i + 1 < n) :
    finalPortReturn n ((i, j), 2) = ((i + 1, j), 1) := by
  exact swapFoldFrom_apply_of_selected initialPortReturn (fullPacket n)
    (fullPacket_pairwise_fresh n)
    (((i, j), 3), ((i + 1, j), 1))
    (southPacket_mem n i j hcell)
    ((i, j), 2) (by rfl)

/-- The same south join sends the target's west port back to the
source's south port. -/
theorem finalPortReturn_south_target (n i j : ℕ)
    (hcell : j < i ∧ i + 1 < n) :
    finalPortReturn n ((i + 1, j), 0) = ((i, j), 3) := by
  exact swapFoldFrom_apply_of_selected_second initialPortReturn (fullPacket n)
    (fullPacket_pairwise_fresh n)
    (((i, j), 3), ((i + 1, j), 1))
    (southPacket_mem n i j hcell)
    ((i + 1, j), 0) (by rfl)

/-- An east E/W join sends the source's north port to the target's
west port. -/
theorem finalPortReturn_east_source (n i j : ℕ)
    (hcell : j + 1 < i ∧ i < n) :
    finalPortReturn n ((i, j), 1) = ((i, j + 1), 0) := by
  exact swapFoldFrom_apply_of_selected initialPortReturn (fullPacket n)
    (fullPacket_pairwise_fresh n)
    (((i, j), 2), ((i, j + 1), 0))
    (eastPacket_mem n i j hcell)
    ((i, j), 1) (by rfl)

/-- The same east join sends the target's south port back to the
source's east port. -/
theorem finalPortReturn_east_target (n i j : ℕ)
    (hcell : j + 1 < i ∧ i < n) :
    finalPortReturn n ((i, j + 1), 3) = ((i, j), 2) := by
  exact swapFoldFrom_apply_of_selected_second initialPortReturn (fullPacket n)
    (fullPacket_pairwise_fresh n)
    (((i, j), 2), ((i, j + 1), 0))
    (eastPacket_mem n i j hcell)
    ((i, j + 1), 3) (by rfl)

/-- A diagonal N/E turn closes the triangular corner: the lower
cell's west port returns to the upper cell's east port. -/
theorem finalPortReturn_turn_source (n i j : ℕ)
    (hcell : j + 1 = i ∧ i + 1 < n) :
    finalPortReturn n ((i + 1, i), 0) = ((i, j), 2) := by
  exact swapFoldFrom_apply_of_selected initialPortReturn (fullPacket n)
    (fullPacket_pairwise_fresh n)
    (((i + 1, i), 1), ((i, j), 2))
    (turnPacket_mem n i j hcell)
    ((i + 1, i), 0) (by rfl)

/-- The four successor equations for the square below row `i`,
between columns `j` and `j+1`. -/
theorem finalPortReturn_square (n i j : ℕ)
    (hcell : j + 1 < i ∧ i + 1 < n) :
    finalPortReturn n ((i, j), 2) = ((i + 1, j), 1) ∧
    finalPortReturn n ((i + 1, j), 1) = ((i + 1, j + 1), 0) ∧
    finalPortReturn n ((i + 1, j + 1), 0) = ((i, j + 1), 3) ∧
    finalPortReturn n ((i, j + 1), 3) = ((i, j), 2) := by
  refine ⟨finalPortReturn_south_source n i j ⟨by omega, hcell.2⟩,
    finalPortReturn_east_source n (i + 1) j ⟨by omega, by omega⟩,
    finalPortReturn_south_target n i (j + 1) ⟨by omega, hcell.2⟩,
    finalPortReturn_east_target n i j ⟨hcell.1, by omega⟩⟩

/-- The three successor equations around a subdiagonal bend. -/
theorem finalPortReturn_triangle (n i : ℕ)
    (hi : 1 ≤ i ∧ i + 1 < n) :
    finalPortReturn n ((i, i - 1), 2) = ((i + 1, i - 1), 1) ∧
    finalPortReturn n ((i + 1, i - 1), 1) = ((i + 1, i), 0) ∧
    finalPortReturn n ((i + 1, i), 0) = ((i, i - 1), 2) := by
  refine ⟨finalPortReturn_south_source n i (i - 1) ⟨by omega, hi.2⟩,
    by simpa only [Nat.sub_add_cancel hi.1] using
      finalPortReturn_east_source n (i + 1) (i - 1)
        ⟨by omega, by omega⟩,
    finalPortReturn_turn_source n i (i - 1) ⟨by omega, hi.2⟩⟩

/-- A square's representative has exactly the four displayed ports
in its entire permutation orbit. -/
theorem square_sameCycle_mem (n i j : ℕ)
    (hcell : j + 1 < i ∧ i + 1 < n)
    (point : Port)
    (hcycle : (finalPortReturn n).SameCycle ((i, j), 2) point) :
    point = ((i, j), 2) ∨ point = ((i + 1, j), 1) ∨
      point = ((i + 1, j + 1), 0) ∨
        point = ((i, j + 1), 3) := by
  obtain ⟨hfirst, hsecond, hthird, hfourth⟩ :=
    finalPortReturn_square n i j hcell
  exact sameCycle_mem_four (finalPortReturn n)
    ((i, j), 2) ((i + 1, j), 1)
    ((i + 1, j + 1), 0) ((i, j + 1), 3)
    point hfirst hsecond hthird hfourth hcycle

/-- A diagonal triangle's representative has exactly its three
displayed ports in the entire permutation orbit. -/
theorem triangle_sameCycle_mem (n i : ℕ)
    (hi : 1 ≤ i ∧ i + 1 < n)
    (point : Port)
    (hcycle : (finalPortReturn n).SameCycle
      ((i, i - 1), 2) point) :
    point = ((i, i - 1), 2) ∨
      point = ((i + 1, i - 1), 1) ∨
        point = ((i + 1, i), 0) := by
  obtain ⟨hfirst, hsecond, hthird⟩ :=
    finalPortReturn_triangle n i hi
  exact sameCycle_mem_three (finalPortReturn n)
    ((i, i - 1), 2) ((i + 1, i - 1), 1)
    ((i + 1, i), 0) point
    hfirst hsecond hthird hcycle

theorem square_reps_notSameCycle
    (n i j k l : ℕ)
    (hfirst : j + 1 < i ∧ i + 1 < n)
    (hdistinct : (i, j) ≠ (k, l)) :
    ¬ (finalPortReturn n).SameCycle
      ((i, j), 2) ((k, l), 2) := by
  intro hcycle
  have hmem := square_sameCycle_mem n i j hfirst
    ((k, l), 2) hcycle
  rcases hmem with h | h | h | h
  · exact hdistinct (congrArg Prod.fst h.symm)
  all_goals simp only [Prod.mk.injEq] at h; omega

theorem triangle_reps_notSameCycle
    (n i k : ℕ)
    (hfirst : 1 ≤ i ∧ i + 1 < n)
    (hdistinct : i ≠ k) :
    ¬ (finalPortReturn n).SameCycle
      ((i, i - 1), 2) ((k, k - 1), 2) := by
  intro hcycle
  have hmem := triangle_sameCycle_mem n i hfirst
    ((k, k - 1), 2) hcycle
  rcases hmem with h | h | h
  · exact hdistinct (congrArg (fun p : Port => p.1.1) h.symm)
  all_goals simp only [Prod.mk.injEq] at h; omega

theorem square_triangle_notSameCycle
    (n i j k : ℕ)
    (hsquare : j + 1 < i ∧ i + 1 < n) :
    ¬ (finalPortReturn n).SameCycle
      ((i, j), 2) ((k, k - 1), 2) := by
  intro hcycle
  have hmem := square_sameCycle_mem n i j hsquare
    ((k, k - 1), 2) hcycle
  rcases hmem with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem square_outer_notSameCycle
    (n i j : ℕ)
    (hsquare : j + 1 < i ∧ i + 1 < n) :
    ¬ (finalPortReturn n).SameCycle
      ((i, j), 2) ((1, 0), 0) := by
  intro hcycle
  have hmem := square_sameCycle_mem n i j hsquare
    ((1, 0), 0) hcycle
  rcases hmem with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem triangle_outer_notSameCycle
    (n i : ℕ)
    (htriangle : 1 ≤ i ∧ i + 1 < n) :
    ¬ (finalPortReturn n).SameCycle
      ((i, i - 1), 2) ((1, 0), 0) := by
  intro hcycle
  have hmem := triangle_sameCycle_mem n i htriangle
    ((1, 0), 0) hcycle
  rcases hmem with h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
