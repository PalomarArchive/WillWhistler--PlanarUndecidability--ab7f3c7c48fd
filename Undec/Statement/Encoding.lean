module

public import Undec.Statement.ClosedCode
public import Undec.Core.Holant.Statement.EncodingProperties

/-! The two fixed-palette machine models use the same serialization. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant

@[simp] theorem encodeRow_toHolant {e : ℕ} (row : Row e) :
    Statement.encodeRow row.toHolant = encodeRow row := rfl

@[simp] theorem encodeRawCode_toHolant (c : Code) :
    Statement.encodeRawCode c.toHolant = encodeCode c := by
  simp [Statement.encodeRawCode, Statement.encodeList, Code.toHolant, encodeCode, encodeList,
    List.flatMap_map, encodeNat, Statement.encodeNat]

@[simp] theorem encodeValue_toHolant {d : ℕ} (P : Presentation d) (x : P.K) :
    Statement.encodeValue P.toHolant x = encodeValue P x := rfl

theorem encodeNat_injective : Function.Injective encodeNat :=
  Statement.encodeNat_injective

theorem encodeValue_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeValue P) :=
  Statement.encodeValue_injective P.toHolant

theorem encodePlaneInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodePlaneInput P) := by
  intro a b hab
  apply Subtype.ext
  have hraw : a.val.toHolant = b.val.toHolant :=
    Statement.encodeRawCode_injective (by simpa [encodePlaneInput] using hab)
  simpa [Code.ofHolant_toHolant _ a.property.1, Code.ofHolant_toHolant _ b.property.1]
    using congrArg Code.ofHolant hraw

end Undec
