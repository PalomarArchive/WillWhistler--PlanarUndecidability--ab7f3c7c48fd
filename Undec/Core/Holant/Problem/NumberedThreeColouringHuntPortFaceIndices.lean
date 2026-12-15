module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortLocalCycles
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Distinct compact face classes of the Hunt half-matrix grid

The complete south/east/turn packet has one orbit for every interior
square, one for every diagonal triangle, and an additional exterior
orbit. This module proves the three families inject into the orbit
quotient for every width. It does not rely on finite-width checking.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket

open Undec.Core.Holant.Source.Permutation

abbrev SquareIndex (n : ℕ) :=
  {cell : ℕ × ℕ // cell.2 + 1 < cell.1 ∧ cell.1 + 1 < n}

abbrev TriangleIndex (n : ℕ) :=
  {row : ℕ // 1 ≤ row ∧ row + 1 < n}

abbrev FaceIndex (n : ℕ) :=
  Unit ⊕ SquareIndex n ⊕ TriangleIndex n

noncomputable instance (n : ℕ) : Fintype (SquareIndex n) := by
  have hfinite : Finite (SquareIndex n) := by
    let embed : SquareIndex n → Fin n × Fin n := fun cell =>
      (⟨cell.val.1, by have := cell.property; omega⟩,
       ⟨cell.val.2, by have := cell.property; omega⟩)
    apply Finite.of_injective embed
    intro first second heq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun pair : Fin n × Fin n => pair.1.val) heq
    · exact congrArg (fun pair : Fin n × Fin n => pair.2.val) heq
  exact Fintype.ofFinite (SquareIndex n)

noncomputable instance (n : ℕ) : Fintype (TriangleIndex n) := by
  have hfinite : Finite (TriangleIndex n) := by
    let embed : TriangleIndex n → Fin n := fun row =>
      ⟨row.val, by have := row.property; omega⟩
    apply Finite.of_injective embed
    intro first second heq
    exact Subtype.ext (congrArg Fin.val heq)
  exact Fintype.ofFinite (TriangleIndex n)

/-- One representative in each expected compact face. -/
def faceRepresentative (n : ℕ) : FaceIndex n → Port
  | Sum.inl _ => ((1, 0), 0)
  | Sum.inr (Sum.inl ⟨(i, j), _⟩) => ((i, j), 2)
  | Sum.inr (Sum.inr ⟨i, _⟩) => ((i, i - 1), 2)

/-- Every square, diagonal triangle, and the exterior determine
different orbits of the complete compact permutation. -/
theorem faceRepresentative_orbit_injective (n : ℕ) :
    Function.Injective (fun face : FaceIndex n =>
      (⟦faceRepresentative n face⟧ :
        OrbitQuotient (finalPortReturn n))) := by
  intro first second heq
  have hcycle : (finalPortReturn n).SameCycle
      (faceRepresentative n first) (faceRepresentative n second) :=
    Quotient.exact heq
  rcases first with (_ | ⟨⟨i, j⟩, hfirst⟩ | ⟨i, hfirst⟩)
  · rcases second with (_ | ⟨⟨k, l⟩, hsecond⟩ | ⟨k, hsecond⟩)
    · rfl
    · exact False.elim
        ((square_outer_notSameCycle n k l hsecond) hcycle.symm)
    · exact False.elim
        ((triangle_outer_notSameCycle n k hsecond) hcycle.symm)
  · rcases second with (_ | ⟨⟨k, l⟩, hsecond⟩ | ⟨k, hsecond⟩)
    · exact False.elim
        ((square_outer_notSameCycle n i j hfirst) hcycle)
    · have hcoords : (i, j) = (k, l) := by
        by_contra hdistinct
        exact (square_reps_notSameCycle n i j k l hfirst hdistinct)
          hcycle
      have hi : i = k := congrArg Prod.fst hcoords
      have hj : j = l := congrArg Prod.snd hcoords
      subst k
      subst l
      rfl
    · exact False.elim
        ((square_triangle_notSameCycle n i j k hfirst) hcycle)
  · rcases second with (_ | ⟨⟨k, l⟩, hsecond⟩ | ⟨k, hsecond⟩)
    · exact False.elim
        ((triangle_outer_notSameCycle n i hfirst) hcycle)
    · exact False.elim
        ((square_triangle_notSameCycle n k l i hsecond) hcycle.symm)
    · have hrows : i = k := by
        by_contra hdistinct
        exact (triangle_reps_notSameCycle n i k hfirst hdistinct)
          hcycle
      subst k
      rfl

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
