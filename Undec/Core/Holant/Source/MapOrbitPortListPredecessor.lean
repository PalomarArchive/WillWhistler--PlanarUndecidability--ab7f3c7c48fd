module

public import Undec.Core.Holant.Source.MapOrbitPortList
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Inverse-rotation orbit rows satisfy the ordered-port convention

The local row is enumerated by inverse rotation. The map's forward
rotation therefore takes every row entry to its cyclic predecessor,
including the wraparound entry and one-port fixed vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

theorem orbitPortList_rotation_prev
    {count : ℕ} (rotation : Equiv.Perm (Fin count))
    (seed : Fin count)
    (port : Fin (orbitPortList rotation.symm seed).length) :
    rotation ((orbitPortList rotation.symm seed).get port) =
      (orbitPortList rotation.symm seed).get
        ((finRotate (orbitPortList rotation.symm seed).length).symm port) := by
  let row := orbitPortList rotation.symm seed
  let previous := (finRotate row.length).symm port
  have hnext := orbitPortList_next_eq_rotation rotation.symm seed
    (row.get previous) (List.get_mem row previous)
  have hnextGet := List.next_getElem row
    (orbitPortList_nodup rotation.symm seed)
    previous.val previous.isLt
  have hindex : (previous.val + 1) % row.length = port.val := by
    have hrotate : finRotate row.length previous = port :=
      (finRotate row.length).apply_symm_apply port
    have hvalue := congrArg Fin.val hrotate
    rw [finRotate_apply] at hvalue
    simpa [Fin.val_add] using hvalue
  have hpow : rotation.symm (row.get previous) = row.get port := by
    simp only [List.get_eq_getElem] at hnext ⊢
    calc
      rotation.symm (row.get previous) =
          row.next (row.get previous) (List.get_mem row previous) := hnext.symm
      _ = row.get port := by
        simpa only [List.get_eq_getElem, hindex] using hnextGet
  rw [← hpow]
  exact rotation.apply_symm_apply (row.get previous)

end Undec.Core.Holant.Source.MapCode
