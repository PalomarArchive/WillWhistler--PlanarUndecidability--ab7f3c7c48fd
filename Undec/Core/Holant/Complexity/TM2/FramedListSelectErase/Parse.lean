module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Predecessor

/-!
# Exact index-product parsing for framed-list select/erase

The first component of the public product is decoded only at the
representation level.  Its doubled payload frame is scanned into reverse
storage and then restored as the literal original little-endian word.
The second component—the complete framed list—remains untouched.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Parsing a product first frame reverses its decoded payload word onto
private storage and stops after the single product delimiter. -/
def scanIndex_evalsInTime
    (buffer : State)
    (bits remaining indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .indexToken buffer
        (productFirstFrame bits ++ remaining)
        indexReverse index borrow selectedReverse
        erasedReverse output)
      (some
        (cfg .restoreIndex (some true)
          remaining (bits.reverse ++ indexReverse)
          index borrow selectedReverse erasedReverse output))
      (2 * bits.length + 1) := by
  induction bits generalizing buffer indexReverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_indexToken_delimiter buffer remaining
            indexReverse index borrow selectedReverse
            erasedReverse output))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .indexToken buffer
              (productFirstFrame (bit :: bits) ++
                remaining)
              indexReverse index borrow selectedReverse
              erasedReverse output)
            (some
              (cfg .indexPayload (some false)
                (bit ::
                  (productFirstFrame bits ++ remaining))
                indexReverse index borrow selectedReverse
                erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
              List.append_assoc] using
                (step_indexToken_payload buffer bit
                  (productFirstFrame bits ++ remaining)
                  indexReverse index borrow selectedReverse
                  erasedReverse output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .indexPayload (some false)
              (bit ::
                (productFirstFrame bits ++ remaining))
              indexReverse index borrow selectedReverse
              erasedReverse output)
            (some
              (cfg .indexToken (some bit)
                (productFirstFrame bits ++ remaining)
                (bit :: indexReverse) index borrow
                selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_indexPayload (some false) bit
            (productFirstFrame bits ++ remaining)
            indexReverse index borrow selectedReverse
            erasedReverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .indexToken buffer
            (productFirstFrame (bit :: bits) ++ remaining)
            indexReverse index borrow selectedReverse
            erasedReverse output)
          (cfg .indexPayload (some false)
            (bit ::
              (productFirstFrame bits ++ remaining))
            indexReverse index borrow selectedReverse
            erasedReverse output)
          (some
            (cfg .indexToken (some bit)
              (productFirstFrame bits ++ remaining)
              (bit :: indexReverse) index borrow
              selectedReverse erasedReverse output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * bits.length + 1)
          (cfg .indexToken buffer
            (productFirstFrame (bit :: bits) ++ remaining)
            indexReverse index borrow selectedReverse
            erasedReverse output)
          (cfg .indexToken (some bit)
            (productFirstFrame bits ++ remaining)
            (bit :: indexReverse) index borrow
            selectedReverse erasedReverse output)
          (some
            (cfg .restoreIndex (some true)
              remaining
              (bits.reverse ++ bit :: indexReverse)
              index borrow selectedReverse erasedReverse
              output))
          (by simpa using firstTwo)
          (induction (some bit)
            (bit :: indexReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc] <;> omega

/-- Restoring a reverse word prepends its original order to the retained
index stack. -/
def restoreIndex_evalsInTime
    (buffer : State)
    (input stored index borrow selectedReverse erasedReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restoreIndex buffer input
        stored index borrow selectedReverse erasedReverse output)
      (some
        (cfg .listStart none input []
          (stored.reverse ++ index) borrow selectedReverse
          erasedReverse output))
      (stored.length + 1) := by
  induction stored generalizing buffer index with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreIndex_nil buffer input index borrow
            selectedReverse erasedReverse output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restoreIndex buffer input
              (bit :: stored) index borrow selectedReverse
              erasedReverse output)
            (some
              (cfg .restoreIndex (some bit) input
                stored (bit :: index) borrow selectedReverse
                erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreIndex_cons buffer bit stored input
            index borrow selectedReverse erasedReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restoreIndex buffer input
            (bit :: stored) index borrow selectedReverse
            erasedReverse output)
          (cfg .restoreIndex (some bit) input
            stored (bit :: index) borrow selectedReverse
            erasedReverse output)
          (some
            (cfg .listStart none input []
              (stored.reverse ++ bit :: index)
              borrow selectedReverse erasedReverse output))
          firstStep
          (induction (some bit) (bit :: index))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Exact public product parse from the standard initial configuration to
the physical list scan with the literal canonical index word retained. -/
def parseInput_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((inputEncoding encoding).encode
          (index, values)))
      (some
        (cfg .listStart none
          ((listBitEncoding encoding).encode values)
          [] (natBitEncoding.encode index)
          [] [] [] []))
      (3 * natBitEncoding.size index + 2) := by
  rw [initList_eq_cfg]
  have scan :=
    scanIndex_evalsInTime none
      (natBitEncoding.encode index)
      ((listBitEncoding encoding).encode values)
      [] [] [] [] [] []
  have restore :=
    restoreIndex_evalsInTime (some true)
      ((listBitEncoding encoding).encode values)
      (natBitEncoding.encode index).reverse
      [] [] [] [] []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * (natBitEncoding.encode index).length + 1)
      ((natBitEncoding.encode index).reverse.length + 1)
      (cfg .indexToken none
        (productFirstFrame
            (natBitEncoding.encode index) ++
          (listBitEncoding encoding).encode values)
        [] [] [] [] [] [])
      (cfg .restoreIndex (some true)
        ((listBitEncoding encoding).encode values)
        (natBitEncoding.encode index).reverse
        [] [] [] [] [])
      (some
        (cfg .listStart none
          ((listBitEncoding encoding).encode values)
          []
          ((natBitEncoding.encode index).reverse.reverse ++ [])
          [] [] [] []))
      (by simpa using scan)
      (by simpa using restore)
  have timeEq :
      (natBitEncoding.encode index).reverse.length + 1 +
          (2 * (natBitEncoding.encode index).length + 1) =
        3 * natBitEncoding.size index + 2 := by
    unfold BitEncoding.size
    simp
    omega
  rw [← timeEq]
  simpa [inputEncoding, prodBitEncoding_encode] using complete

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
