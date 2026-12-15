module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntWeakCrossoverAudit

/-!
# Exact fixed-boundary colour count for the Hunt crossover

A finite kernel-checked case split eliminates every improper partial
vertex colouring. The eighteen surviving assignments are exactly two
explicit templates for each ordered input pair. No native evaluation
or external SAT certificate enters the theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def huntWeakVertexProper (colour : Fin 17 → Fin 3) : Prop :=
  ∀ edge : Fin 32,
    colour (huntWeakCrossoverEdge edge).1 ≠
      colour (huntWeakCrossoverEdge edge).2

instance (colour : Fin 17 → Fin 3) : Decidable (huntWeakVertexProper colour) := by
  unfold huntWeakVertexProper
  infer_instance

/-- The next colour in the cyclic order. -/
def huntNext : Fin 3 → Fin 3 := ![1, 2, 0]

/-- The second successor in the cyclic order. -/
def huntNextTwo : Fin 3 → Fin 3 := ![2, 0, 1]

/-- The least colour distinct from both inputs. -/
def huntThird (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else
    if x ≠ 1 ∧ y ≠ 1 then 1 else 2

/-- The first of the two solutions for any ordered input colours. -/
def huntWeakTemplateFirst (x y : Fin 3) : Fin 17 → Fin 3 :=
  if x = y then
    let a := huntNext x
    let b := huntNextTwo x
    ![x,x,x,x,a,a,b,b,x,b,x,a,a,b,a,a,b]
  else
    let z := huntThird x y
    ![x,y,x,y,z,y,z,x,z,x,z,y,x,z,y,z,z]

/-- The second solution swaps the two spare colours in the equal case;
in the unequal case only interior vertex 12 changes. -/
def huntWeakTemplateSecond (x y : Fin 3) : Fin 17 → Fin 3 :=
  if x = y then
    let a := huntNext x
    let b := huntNextTwo x
    ![x,x,x,x,b,b,a,a,x,a,x,b,b,a,b,b,a]
  else
    let z := huntThird x y
    ![x,y,x,y,z,y,z,x,z,x,z,y,y,z,y,z,z]

/-- Both displayed states are proper and have the required boundary. -/
theorem huntWeakTemplates_proper (x y : Fin 3) :
    huntWeakVertexProper (huntWeakTemplateFirst x y) ∧
    huntWeakVertexProper (huntWeakTemplateSecond x y) := by
  fin_cases x <;> fin_cases y <;> decide

theorem huntWeakTemplates_ports (x y : Fin 3) :
    huntWeakTemplateFirst x y 0 = x ∧
    huntWeakTemplateFirst x y 1 = y ∧
    huntWeakTemplateFirst x y 2 = x ∧
    huntWeakTemplateFirst x y 3 = y ∧
    huntWeakTemplateSecond x y 0 = x ∧
    huntWeakTemplateSecond x y 1 = y ∧
    huntWeakTemplateSecond x y 2 = x ∧
    huntWeakTemplateSecond x y 3 = y := by
  fin_cases x <;> fin_cases y <;> decide

theorem huntWeakTemplates_distinct (x y : Fin 3) :
    huntWeakTemplateFirst x y ≠ huntWeakTemplateSecond x y := by
  intro heq
  have h := congrArg (fun colour : Fin 17 → Fin 3 => colour 12) heq
  have hne : ∀ x y : Fin 3, huntWeakTemplateFirst x y 12 ≠
      huntWeakTemplateSecond x y 12 := by decide
  exact hne x y h

/-- Checked finite elimination certificate. The 32 inequalities
are in the exact order of `huntWeakCrossoverEdge`; each `fin_cases`
step branches over three colours and `simp_all` removes impossible
partial assignments immediately. -/
private theorem huntWeakVertexFiniteCertificate
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : Fin 3)
    (e0 : c0 ≠ c4)
    (e1 : c0 ≠ c5)
    (e2 : c0 ≠ c6)
    (e3 : c1 ≠ c4)
    (e4 : c1 ≠ c7)
    (e5 : c1 ≠ c16)
    (e6 : c2 ≠ c11)
    (e7 : c2 ≠ c13)
    (e8 : c2 ≠ c14)
    (e9 : c2 ≠ c15)
    (e10 : c2 ≠ c16)
    (e11 : c3 ≠ c6)
    (e12 : c3 ≠ c9)
    (e13 : c3 ≠ c15)
    (e14 : c4 ≠ c7)
    (e15 : c5 ≠ c6)
    (e16 : c5 ≠ c7)
    (e17 : c5 ≠ c8)
    (e18 : c5 ≠ c9)
    (e19 : c7 ≠ c8)
    (e20 : c7 ≠ c10)
    (e21 : c7 ≠ c14)
    (e22 : c8 ≠ c9)
    (e23 : c8 ≠ c14)
    (e24 : c9 ≠ c14)
    (e25 : c9 ≠ c15)
    (e26 : c10 ≠ c11)
    (e27 : c10 ≠ c12)
    (e28 : c11 ≠ c13)
    (e29 : c11 ≠ c16)
    (e30 : c12 ≠ c13)
    (e31 : c13 ≠ c14)
    : ![c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16] = huntWeakTemplateFirst c0 c1 ∨
      ![c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16] = huntWeakTemplateSecond c0 c1 := by
  all_goals fin_cases c7 <;> simp_all
  all_goals fin_cases c5 <;> simp_all
  all_goals fin_cases c8 <;> simp_all
  all_goals fin_cases c9 <;> simp_all
  all_goals fin_cases c14 <;> simp_all
  all_goals fin_cases c0 <;> simp_all
  all_goals fin_cases c1 <;> simp_all
  all_goals fin_cases c2 <;> simp_all
  all_goals fin_cases c3 <;> simp_all
  all_goals fin_cases c4 <;> simp_all
  all_goals fin_cases c6 <;> simp_all
  all_goals fin_cases c10 <;> simp_all
  all_goals fin_cases c11 <;> simp_all
  all_goals fin_cases c12 <;> simp_all
  all_goals fin_cases c13 <;> simp_all
  all_goals fin_cases c15 <;> simp_all
  all_goals fin_cases c16 <;> simp_all
  all_goals decide

/-- Every proper vertex colouring is one of the two displayed states
for its ordered input pair. -/
theorem huntWeakVertexProper_eq_template
    (x y : Fin 3) (colour : Fin 17 → Fin 3)
    (hproper : huntWeakVertexProper colour)
    (hx : colour 0 = x) (hy : colour 1 = y) :
    colour = huntWeakTemplateFirst x y ∨
      colour = huntWeakTemplateSecond x y := by
  have h := huntWeakVertexFiniteCertificate
    (colour 0) (colour 1) (colour 2) (colour 3)
    (colour 4) (colour 5) (colour 6) (colour 7)
    (colour 8) (colour 9) (colour 10) (colour 11)
    (colour 12) (colour 13) (colour 14) (colour 15)
    (colour 16)
    (hproper 0) (hproper 1) (hproper 2) (hproper 3)
    (hproper 4) (hproper 5) (hproper 6) (hproper 7)
    (hproper 8) (hproper 9) (hproper 10) (hproper 11)
    (hproper 12) (hproper 13) (hproper 14) (hproper 15)
    (hproper 16) (hproper 17) (hproper 18) (hproper 19)
    (hproper 20) (hproper 21) (hproper 22) (hproper 23)
    (hproper 24) (hproper 25) (hproper 26) (hproper 27)
    (hproper 28) (hproper 29) (hproper 30) (hproper 31)
  have hvector : colour = ![
      colour 0, colour 1, colour 2, colour 3,
      colour 4, colour 5, colour 6, colour 7,
      colour 8, colour 9, colour 10, colour 11,
      colour 12, colour 13, colour 14, colour 15,
      colour 16] := by
    funext vertex
    fin_cases vertex <;> rfl
  rcases h with h | h
  · exact Or.inl (by simpa only [hx, hy] using hvector.trans h)
  · exact Or.inr (by simpa only [hx, hy] using hvector.trans h)

/-- Both full-colour signals propagate through every proper state. -/
theorem huntWeakVertexProper_propagatesPorts
    (colour : Fin 17 → Fin 3)
    (hproper : huntWeakVertexProper colour) :
    colour 2 = colour 0 ∧ colour 3 = colour 1 := by
  rcases huntWeakVertexProper_eq_template
      (colour 0) (colour 1) colour hproper rfl rfl with h | h
  · rw [h]
    have hp := huntWeakTemplates_ports (colour 0) (colour 1)
    exact ⟨hp.2.2.1.trans hp.1.symm,
      hp.2.2.2.1.trans hp.2.1.symm⟩
  · rw [h]
    have hp := huntWeakTemplates_ports (colour 0) (colour 1)
    exact ⟨hp.2.2.2.2.2.2.1.trans hp.2.2.2.2.1.symm,
      hp.2.2.2.2.2.2.2.trans hp.2.2.2.2.2.1.symm⟩

/-- Proper vertex colourings with four fixed exterior terminal colours. -/
def huntWeakVertexBoundaryFibre (x y xp yp : Fin 3) :
    Finset (Fin 17 → Fin 3) :=
  Finset.univ.filter fun colour =>
    huntWeakVertexProper colour ∧
      colour 0 = x ∧ colour 1 = y ∧
      colour 2 = xp ∧ colour 3 = yp

/-- Exactly two extensions for consistent signals, and none otherwise. -/
theorem huntWeakVertexBoundaryFibre_card (x y xp yp : Fin 3) :
    (huntWeakVertexBoundaryFibre x y xp yp).card =
      if xp = x ∧ yp = y then 2 else 0 := by
  classical
  by_cases hxy : xp = x ∧ yp = y
  · obtain ⟨hxp, hyp⟩ := hxy
    subst xp
    subst yp
    have hset : huntWeakVertexBoundaryFibre x y x y =
        {huntWeakTemplateFirst x y, huntWeakTemplateSecond x y} := by
      ext colour
      simp only [huntWeakVertexBoundaryFibre, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hproper, hx, hy, -, -⟩
        exact huntWeakVertexProper_eq_template x y colour hproper hx hy
      · rintro (rfl | rfl)
        · exact ⟨(huntWeakTemplates_proper x y).1,
            (huntWeakTemplates_ports x y).1,
            (huntWeakTemplates_ports x y).2.1,
            (huntWeakTemplates_ports x y).2.2.1,
            (huntWeakTemplates_ports x y).2.2.2.1⟩
        · exact ⟨(huntWeakTemplates_proper x y).2,
            (huntWeakTemplates_ports x y).2.2.2.2.1,
            (huntWeakTemplates_ports x y).2.2.2.2.2.1,
            (huntWeakTemplates_ports x y).2.2.2.2.2.2.1,
            (huntWeakTemplates_ports x y).2.2.2.2.2.2.2⟩
    rw [hset, ite_eq_left ⟨rfl, rfl⟩]
    exact Finset.card_pair (huntWeakTemplates_distinct x y)
  · have hempty : huntWeakVertexBoundaryFibre x y xp yp = ∅ := by
      ext colour
      simp
      intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨-, hproper, hx, hy, hxp, hyp⟩
      have hports := huntWeakVertexProper_propagatesPorts colour hproper
      exact hxy ⟨hxp.symm.trans (hports.1.trans hx),
        hyp.symm.trans (hports.2.trans hy)⟩
    rw [hempty, ite_eq_right hxy]
    rfl

end Undec.Core.Holant.Problem
