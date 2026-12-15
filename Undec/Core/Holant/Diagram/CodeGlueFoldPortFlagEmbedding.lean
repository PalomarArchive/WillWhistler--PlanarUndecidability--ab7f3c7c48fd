module

public import Undec.Core.Holant.Diagram.CodeGlueFoldPairingEmbedding
public import Undec.Core.Holant.Diagram.CodeGlueFoldAllFarPairing

/-!
# Vertex port origins through interface closure

Interface gluing deletes boundary flags and compresses surviving flag
indices. All vertex ports survive in order. The fold's canonical flag
embedding sends every final vertex port back to its initial port flag.
This is the flag-level input for transporting genuine physical edges
across substitution, independently of any colouring semantics.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Encoding.IndexRemoval

theorem stepFlagEmbedding_portFlag
    {outer n : ℕ} (input : InterfaceCode outer (n + 1))
    (vertex : Fin input.step.code.vertexCount)
    (port : Fin (input.step.code.arity vertex)) :
    input.stepFlagEmbedding
        (input.step.code.portFlag vertex port) =
      input.code.portFlag
        (Fin.cast input.step_vertexCount vertex)
        (Fin.cast (input.step_arity_cast vertex) port) := by
  let oldVertex := Fin.cast input.step_vertexCount vertex
  let oldPort := Fin.cast (input.step_arity_cast vertex) port
  let old := input.stepFlagEmbedding
    (input.step.code.portFlag vertex port)
  let desired := input.code.portFlag oldVertex oldPort
  have hnew : (input.step.code.portFlag vertex port).val =
      compressTwo
        (input.code.boundaryFlag input.leftLastIndex).val
        (input.code.boundaryFlag input.rightLastIndex).val
        desired.val := by
    exact ShapeCode.gluePair_portFlag_val
      input.code input.wellFormed input.leftLastIndex
      input.rightLastIndex input.leftLastIndex_ne_rightLastIndex
      oldVertex oldPort
  have hold :
      compressTwo
        (input.code.boundaryFlag input.leftLastIndex).val
        (input.code.boundaryFlag input.rightLastIndex).val
        old.val =
      (input.step.code.portFlag vertex port).val := by
    exact input.code.survivingFlagEquiv_symm_compress
      input.wellFormed input.leftLastIndex
      input.rightLastIndex input.leftLastIndex_ne_rightLastIndex
      (input.step.code.portFlag vertex port)
  have hneOldFirst : old ≠
      input.code.boundaryFlag input.leftLastIndex := by
    exact ((input.code.survivingFlagEquiv input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm
        (input.step.code.portFlag vertex port)).property.1
  have hneOldSecond : old ≠
      input.code.boundaryFlag input.rightLastIndex := by
    exact ((input.code.survivingFlagEquiv input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm
        (input.step.code.portFlag vertex port)).property.2
  have hneDesiredFirst : desired ≠
      input.code.boundaryFlag input.leftLastIndex := by
    exact (input.code.structuralDiagram input.wellFormed)
      |>.portFlag_ne_boundaryFlag oldVertex oldPort input.leftLastIndex
  have hneDesiredSecond : desired ≠
      input.code.boundaryFlag input.rightLastIndex := by
    exact (input.code.structuralDiagram input.wellFormed)
      |>.portFlag_ne_boundaryFlag oldVertex oldPort input.rightLastIndex
  apply Fin.ext
  apply compressTwo_injectiveOn
  · intro heq
    exact (input.code.selectedBoundaryFlags_ne input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex) (Fin.ext heq)
  · intro heq
    exact hneOldFirst (Fin.ext heq)
  · intro heq
    exact hneOldSecond (Fin.ext heq)
  · intro heq
    exact hneDesiredFirst (Fin.ext heq)
  · intro heq
    exact hneDesiredSecond (Fin.ext heq)
  · exact hold.trans hnew

/-- Every ordered vertex port in the completely closed interface has
exactly its original flag as the fold embedding's origin. -/
theorem closeFlagEmbedding_portFlag
    {outer : ℕ} (arity : ℕ) (input : InterfaceCode outer arity)
    (vertex : Fin (input.close arity).code.vertexCount)
    (port : Fin ((input.close arity).code.arity vertex)) :
    input.closeFlagEmbedding arity
        ((input.close arity).code.portFlag vertex port) =
      input.code.portFlag
        (Fin.cast (input.close_vertexCount arity) vertex)
        (Fin.cast (input.close_arity arity vertex) port) := by
  induction arity with
  | zero => rfl
  | succ n ih =>
      change input.stepFlagEmbedding
          (input.step.closeFlagEmbedding n
            ((input.step.close n).code.portFlag vertex port)) = _
      rw [ih input.step vertex port]
      exact input.stepFlagEmbedding_portFlag
        (Fin.cast (input.step.close_vertexCount n) vertex)
        (Fin.cast (input.step.close_arity n vertex) port)

/-- An old physical edge between two vertex ports is still exactly
that edge after all interface pairs are glued. Boundary-incident edges
are intentionally excluded and use the separate far-end law. -/
theorem close_pairing_portFlags_of_input
    {outer : ℕ} (arity : ℕ) (input : InterfaceCode outer arity)
    (first second : Fin (input.close arity).code.vertexCount)
    (firstPort : Fin ((input.close arity).code.arity first))
    (secondPort : Fin ((input.close arity).code.arity second))
    (hpair : input.code.pairing
        (input.code.portFlag
          (Fin.cast (input.close_vertexCount arity) first)
          (Fin.cast (input.close_arity arity first) firstPort)) =
        input.code.portFlag
          (Fin.cast (input.close_vertexCount arity) second)
          (Fin.cast (input.close_arity arity second) secondPort)) :
    (input.close arity).code.pairing
        ((input.close arity).code.portFlag first firstPort) =
      (input.close arity).code.portFlag second secondPort := by
  apply input.close_pairing_of_survivingMate arity
  simpa only [input.closeFlagEmbedding_portFlag] using hpair

/-- If both ends of an interface pair lead to actual vertex ports,
the complete fold joins exactly those two final ports by one physical
edge. This is the cross-component edge used in disc replacement. -/
theorem close_pairing_portFlags_of_interfaceFar
    {outer : ℕ} (arity : ℕ) (input : InterfaceCode outer arity)
    (interfacePort : Fin arity)
    (leftVertex rightVertex : Fin (input.close arity).code.vertexCount)
    (leftPort : Fin ((input.close arity).code.arity leftVertex))
    (rightPort : Fin ((input.close arity).code.arity rightVertex))
    (hleft : input.code.pairing (input.leftInterfaceFlag interfacePort) =
      input.code.portFlag
        (Fin.cast (input.close_vertexCount arity) leftVertex)
        (Fin.cast (input.close_arity arity leftVertex) leftPort))
    (hright : input.code.pairing (input.rightInterfaceFlag interfacePort) =
      input.code.portFlag
        (Fin.cast (input.close_vertexCount arity) rightVertex)
        (Fin.cast (input.close_arity arity rightVertex) rightPort)) :
    (input.close arity).code.pairing
        ((input.close arity).code.portFlag leftVertex leftPort) =
      (input.close arity).code.portFlag rightVertex rightPort := by
  apply input.close_pairing_interfaceFar arity interfacePort
  · rw [input.closeFlagEmbedding_portFlag]
    exact hleft.symm
  · rw [input.closeFlagEmbedding_portFlag]
    exact hright.symm

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
