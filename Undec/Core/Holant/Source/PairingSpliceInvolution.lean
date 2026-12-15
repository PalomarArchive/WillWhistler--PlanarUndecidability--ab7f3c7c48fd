module

public import Undec.Core.Holant.Source.Substitution.MapSplice

/-!
# Pairing laws after two-dart splice

The structural splice operation returns a permutation on the survivor
carrier.  This file proves that it remains an involution without fixed
points whenever the old permutation had those properties.

These are the exact closure facts needed to iterate two-dart suppression.
No rotation, component, Euler, map, shape, or planarity theorem appears
here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- Splicing two displayed darts out of a fixed-point-free involution
again gives an involution. -/
theorem splicePairing_involutive
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive pairing)
    (hfixedPointFree :
      ∀ point, pairing point ≠ point)
    (first second : α)
    (hdistinct : first ≠ second) :
    Function.Involutive
      (splicePairing
        pairing first second hdistinct) := by
  intro survivor
  apply Subtype.ext
  by_cases hpairedFirst :
      pairing survivor.val = first
  · have hfirstPartner :
        pairing first = survivor.val := by
      calc
        pairing first =
            pairing (pairing survivor.val) :=
          (congrArg pairing hpairedFirst).symm
        _ = survivor.val :=
          hinvolutive survivor.val
    have hfirstValue :
        (splicePairing
          pairing first second hdistinct
          survivor).val =
            pairing second := by
      rw [splicePairing_apply_val
        pairing hinvolutive hfixedPointFree
        first second hdistinct survivor,
        ite_eq_left hpairedFirst]
    rw [splicePairing_apply_val
      pairing hinvolutive hfixedPointFree
      first second hdistinct
      (splicePairing
        pairing first second hdistinct
        survivor)]
    change
      (if
          pairing
              ((splicePairing
                pairing first second hdistinct
                survivor).val) =
            first
        then pairing second
        else if
            pairing
                ((splicePairing
                  pairing first second hdistinct
                  survivor).val) =
              second
          then pairing first
          else
            pairing
              ((splicePairing
                pairing first second hdistinct
                survivor).val)) =
        survivor.val
    rw [hfirstValue,
      hinvolutive second,
      ite_eq_right hdistinct.symm,
      ite_eq_left rfl,
      hfirstPartner]
  · by_cases hpairedSecond :
        pairing survivor.val = second
    · have hsecondPartner :
          pairing second = survivor.val := by
        calc
          pairing second =
              pairing (pairing survivor.val) :=
            (congrArg pairing
              hpairedSecond).symm
          _ = survivor.val :=
            hinvolutive survivor.val
      have hsecondValue :
          (splicePairing
            pairing first second hdistinct
            survivor).val =
              pairing first := by
        rw [splicePairing_apply_val
          pairing hinvolutive hfixedPointFree
          first second hdistinct survivor,
          ite_eq_right hpairedFirst,
          ite_eq_left hpairedSecond]
      rw [splicePairing_apply_val
        pairing hinvolutive hfixedPointFree
        first second hdistinct
        (splicePairing
          pairing first second hdistinct
          survivor)]
      change
        (if
            pairing
                ((splicePairing
                  pairing first second hdistinct
                  survivor).val) =
              first
          then pairing second
          else if
              pairing
                  ((splicePairing
                    pairing first second hdistinct
                    survivor).val) =
                second
            then pairing first
            else
              pairing
                ((splicePairing
                  pairing first second hdistinct
                  survivor).val)) =
          survivor.val
      rw [hsecondValue,
        hinvolutive first,
        ite_eq_left rfl,
        hsecondPartner]
    · have hvalue :
          (splicePairing
            pairing first second hdistinct
            survivor).val =
              pairing survivor.val := by
        rw [splicePairing_apply_val
          pairing hinvolutive hfixedPointFree
          first second hdistinct survivor,
          ite_eq_right hpairedFirst,
          ite_eq_right hpairedSecond]
      rw [splicePairing_apply_val
        pairing hinvolutive hfixedPointFree
        first second hdistinct
        (splicePairing
          pairing first second hdistinct
          survivor)]
      change
        (if
            pairing
                ((splicePairing
                  pairing first second hdistinct
                  survivor).val) =
              first
          then pairing second
          else if
              pairing
                  ((splicePairing
                    pairing first second hdistinct
                    survivor).val) =
                second
            then pairing first
            else
              pairing
                ((splicePairing
                  pairing first second hdistinct
                  survivor).val)) =
          survivor.val
      rw [hvalue,
        hinvolutive survivor.val,
        ite_eq_right survivor.prop.1,
        ite_eq_right survivor.prop.2]

/-- Splicing two displayed darts out of a fixed-point-free involution
introduces no fixed point. -/
theorem splicePairing_fixedPointFree
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive pairing)
    (hfixedPointFree :
      ∀ point, pairing point ≠ point)
    (first second : α)
    (hdistinct : first ≠ second) :
    ∀ survivor,
      splicePairing
          pairing first second hdistinct
          survivor ≠
        survivor := by
  intro survivor hequal
  have hvalue :=
    congrArg Subtype.val hequal
  rw [splicePairing_apply_val
    pairing hinvolutive hfixedPointFree
    first second hdistinct survivor] at hvalue
  by_cases hpairedFirst :
      pairing survivor.val = first
  · rw [ite_eq_left hpairedFirst] at hvalue
    have hback :=
      congrArg pairing hvalue
    rw [hinvolutive second,
      hpairedFirst] at hback
    exact hdistinct hback.symm
  · by_cases hpairedSecond :
        pairing survivor.val = second
    · rw [ite_eq_right hpairedFirst,
        ite_eq_left hpairedSecond] at hvalue
      have hback :=
        congrArg pairing hvalue
      rw [hinvolutive first,
        hpairedSecond] at hback
      exact hdistinct hback
    · rw [ite_eq_right hpairedFirst,
        ite_eq_right hpairedSecond] at hvalue
      exact hfixedPointFree survivor.val
        hvalue

end Undec.Core.Holant.Source.Permutation
