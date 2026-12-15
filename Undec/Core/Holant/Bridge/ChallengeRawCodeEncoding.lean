module

public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Statement.RawCodeEncoding

/-!
# Size comparison between planar-input bit representations

The challenge's official alphabet is encoded in fixed three-bit symbols for
the machine bridge. The reusable raw-code Boolean encoding has a comparable
length on every certified planar input. These are size facts; a TM2 machine
that translates between the representations remains to be constructed.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

theorem rawCodeBitEncoding_size_le_three_planeInputBitEncoding
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    rawCodeBitEncoding.size input.val ≤
      3 * (planeInputBitEncoding P).size input := by
  have h := rawCodeBitEncoding_size_le_encodePlaneInput_length P input
  rw [planeInputBitEncoding, bitizedEncoding_size]
  omega

theorem planeInputBitEncoding_size_le_three_rawCodeBitEncoding
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (planeInputBitEncoding P).size input ≤
      3 * rawCodeBitEncoding.size input.val := by
  have h := encodePlaneInput_length_le_rawCodeBitEncoding_size P input
  rw [planeInputBitEncoding, bitizedEncoding_size]
  omega

end Undec.Core.Holant.Bridge
