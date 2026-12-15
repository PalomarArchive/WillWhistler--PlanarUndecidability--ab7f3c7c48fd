module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryDirectPorts
public import Undec.Core.Holant.Diagram.HalfEdgeCircles
public import Undec.Core.Holant.Diagram.Isomorphism

/-!
# Semantic isomorphism for closed RawCode recovery

The recovered raw code has the same flags, ordered ports, attachments,
pairing, and vertex signatures as the input closed bipartite numeric code.
Its denotation is isomorphic to the input denotation after removing free
circles. The circle factor is recovered separately in evaluation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Ordered ports are preserved by the recovered flag and vertex maps. -/
theorem recoveredPortFlag_commutes
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : Fin ((recoverClosedRawCode code hwell hclosed
      hbipartite).left.length +
      (recoverClosedRawCode code hwell hclosed hbipartite).right.length))
    (port : Fin (code.shape.arity
      (recoveredVertexEquiv code hwell hclosed hbipartite vertex))) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    let F := recoveredFlagEquiv code hwell hclosed hbipartite
    let V := recoveredVertexEquiv code hwell hclosed hbipartite
    code.shape.portFlag (V vertex) port =
      F ((closedShape raw hleft hright).portFlag vertex
        (Fin.cast (recoveredVertex_arity code hwell hclosed
          hbipartite vertex) port)) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  revert port
  refine Fin.addCases ?_ ?_ vertex
  · intro index port
    let q : Fin (raw.left.get index).ports.length :=
      Fin.cast (recoveredLeftArity code hwell hclosed hbipartite index) port
    have h := recoveredDirectLeft_portFlag code hwell hclosed
      hbipartite index q
    convert h.symm using 1
    all_goals
      congr 1

  · intro index port
    let q : Fin (raw.right.get index).ports.length :=
      Fin.cast (recoveredRightArity code hwell hclosed hbipartite index) port
    have h := recoveredDirectRight_portFlag code hwell hclosed
      hbipartite index q
    convert h.symm using 1
    all_goals
      congr 1

/-- Transporting a port index through an arity equality preserves a palette
signature value. -/
theorem closedPaletteSignature_cast
    {K : Type} [Zero K] {d first second : ℕ}
    (palette : Palette K d) (heq : first = second)
    (label : Bool × ℕ) (assignment : Fin second → Fin d) :
    closedPaletteSignature palette first label
        (fun port => assignment (Fin.cast heq port)) =
      closedPaletteSignature palette second label assignment := by
  cases heq
  rfl

/-- Attachments are preserved by the recovered flag and vertex maps. -/
theorem recoveredAttach_commutes
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (flag : Fin (closedShape
      (recoverClosedRawCode code hwell hclosed hbipartite)
      (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
      (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)).flagCount) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    let F := recoveredFlagEquiv code hwell hclosed hbipartite
    let V := recoveredVertexEquiv code hwell hclosed hbipartite
    code.shape.attach (F flag) =
      ((closedShape raw hleft hright).attach flag).map V
        (Equiv.cast (congrArg Fin hclosed.symm)) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let F := recoveredFlagEquiv code hwell hclosed hbipartite
  let V := recoveredVertexEquiv code hwell hclosed hbipartite
  have hvertex : ∃ vertex,
      (closedShape raw hleft hright).attach flag = Sum.inl vertex := by
    cases h : (closedShape raw hleft hright).attach flag with
    | inl vertex => exact ⟨vertex, rfl⟩
    | inr boundary => exact Fin.elim0 boundary
  obtain ⟨vertex, hattach⟩ := hvertex
  obtain ⟨sourcePort, hsource⟩ :=
    (closedShape_wellFormed raw hleft hright).portFlag_complete
      vertex flag hattach
  let hcount := recoveredVertex_arity code hwell hclosed
    hbipartite vertex
  let port : Fin (code.shape.arity (V vertex)) :=
    Fin.cast hcount.symm sourcePort
  have hport : F flag = code.shape.portFlag (V vertex) port := by
    have h := recoveredPortFlag_commutes code hwell hclosed hbipartite
      vertex port
    have hcast : Fin.cast hcount port = sourcePort := by
      apply Fin.ext
      calc
        (Fin.cast hcount port).val = port.val := Fin.val_cast _ _
        _ = sourcePort.val := Fin.val_cast _ _
    have h' : code.shape.portFlag (V vertex) port =
        F ((closedShape raw hleft hright).portFlag
          vertex sourcePort) := by
      convert h using 1
      congr 1
    exact (congrArg F hsource.symm).trans h'.symm
  calc
    code.shape.attach (F flag) =
        code.shape.attach (code.shape.portFlag (V vertex) port) :=
      congrArg code.shape.attach hport
    _ = Sum.inl (V vertex) := hwell.attach_portFlag _ _
    _ = ((closedShape raw hleft hright).attach flag).map V
        (Equiv.cast (congrArg Fin hclosed.symm)) := by
      exact congrArg
        (fun s => Sum.map V (Equiv.cast (congrArg Fin hclosed.symm)) s)
        hattach.symm

set_option maxHeartbeats 2000000 in
/-- A closed bipartite numeric code is semantically isomorphic to the
recovered raw code, apart from its free-circle count. -/
noncomputable def recoveredRawCode_isomorphism
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    HalfEdge.Isomorphism
      ((closedLabelledCode raw hleft hright).denote
        (closedShape_wellFormed raw hleft hright)
        (closedPaletteSignature palette))
      ((code.denote hwell (closedPaletteSignature palette)).withoutCircles) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let F := recoveredFlagEquiv code hwell hclosed hbipartite
  let V := recoveredVertexEquiv code hwell hclosed hbipartite
  refine {
    flagEquiv := F
    vertexEquiv := V
    boundaryEquiv := Equiv.cast (congrArg Fin hclosed.symm)
    attach_commutes := ?_
    pairing_commutes := ?_
    arity_eq := ?_
    signature_eq := ?_
    portFlag_commutes := ?_
    boundaryFlag_commutes := ?_
    circles_eq := ?_ }
  · intro flag
    exact recoveredAttach_commutes code hwell hclosed hbipartite flag
  · intro flag
    change code.shape.pairing (F flag) =
      F ((closedShape raw hleft hright).pairing flag)
    exact recoveredFlagEquiv_pairing code hwell hclosed hbipartite flag
  · intro vertex
    exact recoveredVertex_arity code hwell hclosed hbipartite vertex
  · intro vertex assignment
    have hlabel := recoveredVertex_label code hwell hclosed
      hbipartite vertex
    change code.signatureCode (V vertex) =
      closedVertexLabel raw vertex at hlabel
    change closedPaletteSignature palette
        (code.shape.arity (V vertex))
        (code.signatureCode (V vertex))
        (fun port => assignment
          (Fin.cast (recoveredVertex_arity code hwell hclosed
            hbipartite vertex) port)) =
      closedPaletteSignature palette
        (closedVertexArity raw vertex)
        (closedVertexLabel raw vertex) assignment
    rw [hlabel]
    exact closedPaletteSignature_cast palette
      (recoveredVertex_arity code hwell hclosed hbipartite vertex)
      (closedVertexLabel raw vertex) assignment
  · intro vertex port
    exact recoveredPortFlag_commutes code hwell hclosed hbipartite vertex port
  · intro boundary
    exact Fin.elim0 boundary
  · rfl

end Undec.Core.Holant.Bridge
