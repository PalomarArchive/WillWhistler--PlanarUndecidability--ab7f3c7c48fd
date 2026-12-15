module

public import Undec.Core.Holant.Bridge.SuperShadowSourcePrefixIdentity
public import Undec.Core.Holant.Core.SuperKoszulPolar

/-!
# Koszul polarization against one face boundary

The polar form is a linear functional in its second edge vector. A
single face boundary reads that functional once at each of the face's
darts. The prefix-potential theorem makes this a telescoping sum,
provided the polar coefficient has its expected local prefix formula.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Source.Permutation
open scoped Classical

/-- The mod-two boundary of a single face of the code's rotation
system, represented as an edge vector. -/
noncomputable def rawUnitFaceCut (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (face : OrbitQuotient (facePerm code rotation)) :
    Fin code.edgeCount → ZMod 2 :=
  fun edge =>
    (if (⟦(edge, false)⟧ :
        OrbitQuotient (facePerm code rotation)) = face then 1 else 0) +
      (if (⟦(edge, true)⟧ :
        OrbitQuotient (facePerm code rotation)) = face then 1 else 0)

/-- Pairing an edge functional with one face boundary is exactly
summing that functional once over the darts in the face orbit. -/
theorem sum_rawUnitFaceCut_mul (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (face : OrbitQuotient (facePerm code rotation))
    (coefficient : Fin code.edgeCount → ZMod 2) :
    (∑ edge : Fin code.edgeCount,
      rawUnitFaceCut code rotation face edge * coefficient edge) =
        ∑ dart : Dart code,
          if (⟦dart⟧ : OrbitQuotient
              (facePerm code rotation)) = face then
            coefficient dart.1 else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro edge _
  simp only [rawUnitFaceCut, Fintype.sum_bool]
  simp [add_mul, ite_mul, add_comm]

/-- The local formula for the polar coefficient: one copy of the edge
bit and the prefix parities at its two darts. -/
def HasKoszulPrefixCoefficientFormula (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) : Prop :=
  ∀ (bits : Fin code.edgeCount → ZMod 2),
    bits ∈ evenEdgeFlows code →
      ∀ edge : Fin code.edgeCount,
        koszulPolarCoefficient code bits edge =
          bits edge +
            dartPrefixPotential code hleft hright bits (edge, false) +
            dartPrefixPotential code hleft hright bits (edge, true)

/-- The coefficient formula follows from finite inversion-order
polarization and even row parity. -/
theorem hasKoszulPrefixCoefficientFormula (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    HasKoszulPrefixCoefficientFormula code hleft hright := by
  intro bits heven edge
  rw [koszulPolarCoefficient_eq_sourcePrefixes code hleft hright]
  rw [sourcePrefixAtDart_eq_dartPrefixPotential_of_even
      code hleft hright bits heven (edge, false),
    sourcePrefixAtDart_eq_dartPrefixPotential_of_even
      code hleft hright bits heven (edge, true)]
  ring

/-- Under the explicit prefix-coefficient formula, a face boundary is
orthogonal to every even flow. The geometric cancellation itself is
fully proved by the face-orbit potential theorem. -/
theorem koszulPolar_rawUnitFaceCut_eq_zero_of_formula
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hformula : HasKoszulPrefixCoefficientFormula
      code hleft hright)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (face : OrbitQuotient (facePerm code rotation)) :
    koszulPolar code bits
      (rawUnitFaceCut code rotation face) = 0 := by
  rw [koszulPolar_eq_sum_coefficient]
  simp_rw [hformula bits heven]
  rw [sum_rawUnitFaceCut_mul]
  have hpair (dart : Dart code) :
      dartPrefixPotential code hleft hright bits (dart.1, false) +
        dartPrefixPotential code hleft hright bits (dart.1, true) =
      dartPrefixPotential code hleft hright bits dart +
        dartPrefixPotential code hleft hright bits (flipDart dart) := by
    rcases dart with ⟨edge, side⟩
    cases side <;> simp [flipDart, add_comm]
  simp only [add_assoc]
  simp_rw [hpair]
  simpa only [add_comm, add_left_comm, add_assoc] using
    sum_dartPotentialDerivative_on_face_eq_zero
      code hleft hright rotation hrotation bits heven face

/-- Every even edge flow is polar orthogonal to each elementary face
cut of a matching rotation system, in any genus. -/
theorem koszulPolar_rawUnitFaceCut_eq_zero
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (face : OrbitQuotient (facePerm code rotation)) :
    koszulPolar code bits
      (rawUnitFaceCut code rotation face) = 0 :=
  koszulPolar_rawUnitFaceCut_eq_zero_of_formula
    code hleft hright rotation hrotation
    (hasKoszulPrefixCoefficientFormula code hleft hright)
    bits heven face

end Undec.Core.Holant.Bridge
