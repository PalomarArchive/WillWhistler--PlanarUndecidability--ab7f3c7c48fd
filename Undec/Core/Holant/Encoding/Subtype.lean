module

public import Undec.Core.Holant.Encoding.Basic

/-!
# Restricting an encoding to a proof-carrying input domain

The encoded word of a subtype value is exactly the word of its underlying
value. The decoder may use classical membership in the predicate; machine
claims use only the encoder.
-/

@[expose] public section

namespace Undec.Core.Holant.BitEncoding

/-- Encode a subtype by the same bits as its underlying value. -/
noncomputable def restrict {α : Type} (encoding : BitEncoding α)
    (predicate : α → Prop) : BitEncoding {value : α // predicate value} := by
  classical
  exact
    { encode := fun value => encoding.encode value.val
      decode := fun word => do
        let value ← encoding.decode word
        if h : predicate value then
          some ⟨value, h⟩
        else
          none
      decode_encode := by
        intro ⟨value, h⟩
        simp [h] }

@[simp] theorem restrict_encode {α : Type} (encoding : BitEncoding α)
    (predicate : α → Prop)
    (value : {value : α // predicate value}) :
    (restrict encoding predicate).encode value =
      encoding.encode value.val := rfl

end Undec.Core.Holant.BitEncoding
