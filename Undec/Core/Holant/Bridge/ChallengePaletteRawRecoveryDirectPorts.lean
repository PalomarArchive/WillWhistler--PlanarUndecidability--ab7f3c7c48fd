module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPortFlags

/-!
# Ordered ports of the recovered direct closed shape

The statement's direct closed-shape encoding reverses each row's port
order. Recovery reverses the original physical port order as well. These
lemmas cancel both reversals, identifying each direct closed-shape port
flag with the matching original numeric flag under the recovered flag and
vertex equivalences.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- The flag equivalence agrees with the recovered dart equivalence on
every numbered statement dart. -/
theorem recoveredFlagEquiv_dart
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (dart : Dart (recoverClosedRawCode code hwell hclosed hbipartite)) :
    (recoveredFlagEquiv code hwell hclosed hbipartite)
        (dartEquiv (recoverClosedRawCode code hwell hclosed hbipartite) dart) =
      (recoveredDartFlagEquiv code hwell hclosed hbipartite) dart := by
  change (recoveredDartFlagEquiv code hwell hclosed hbipartite)
      ((dartEquiv (recoverClosedRawCode code hwell hclosed
        hbipartite)).symm
        (dartEquiv (recoverClosedRawCode code hwell hclosed hbipartite)
          dart)) = _
  simp

/-- A false-side recovered row is in reverse physical port order. -/
theorem recoveredFalseRow_flagRev
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (port : Fin (recoverFalseRow code vertex).ports.length) :
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E (((recoverFalseRow code vertex).ports.get (Fin.rev port)), false) =
      code.shape.portFlag vertex.val
        (Fin.cast (recoverFalseRow_ports_length code vertex) port) := by
  dsimp only
  have h := recoveredFalseRow_flag code hwell hclosed hbipartite vertex
    (Fin.cast (recoverFalseRow_ports_length code vertex) port)
  have hindex : Fin.cast (recoverFalseRow_ports_length code vertex).symm
      (Fin.rev (Fin.cast (recoverFalseRow_ports_length code vertex) port)) =
        Fin.rev port := by
    apply Fin.ext
    simp [Fin.val_rev]
    rw [← recoverFalseRow_ports_length code vertex]
  rw [hindex] at h
  exact h

/-- A true-side recovered row is in reverse physical port order. -/
theorem recoveredTrueRow_flagRev
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (port : Fin (recoverTrueRow code hwell hclosed hbipartite vertex).ports.length) :
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E (((recoverTrueRow code hwell hclosed hbipartite vertex).ports.get
        (Fin.rev port)), true) =
      code.shape.portFlag vertex.val
        (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
          hbipartite vertex) port) := by
  dsimp only
  have h := recoveredTrueRow_flag code hwell hclosed hbipartite vertex
    (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
      hbipartite vertex) port)
  have hindex : Fin.cast
      (recoverTrueRow_ports_length code hwell hclosed hbipartite vertex).symm
      (Fin.rev (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
        hbipartite vertex) port)) = Fin.rev port := by
    apply Fin.ext
    simp [Fin.val_rev]
    rw [← recoverTrueRow_ports_length code hwell hclosed hbipartite vertex]
  rw [hindex] at h
  exact h

/-- An ordered port of a recovered left vertex denotes its original
physical flag. -/
theorem recoveredDirectLeft_portFlag
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).left.length)
    (port : Fin ((recoverClosedRawCode code hwell hclosed
      hbipartite).left.get index).ports.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    let F := recoveredFlagEquiv code hwell hclosed hbipartite
    let V := recoveredVertexEquiv code hwell hclosed hbipartite
    F ((closedShape raw hleft hright).portFlag
        (Fin.castAdd raw.right.length index)
        (Fin.cast (by simp [raw, closedShape, ShapeCode.closedMatching,
          closedVertexArity]) port)) =
      code.shape.portFlag
        (V (Fin.castAdd raw.right.length index))
        (Fin.cast (recoveredLeftArity code hwell hclosed
          hbipartite index).symm port) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let F := recoveredFlagEquiv code hwell hclosed hbipartite
  let V := recoveredVertexEquiv code hwell hclosed hbipartite
  have hclosedFlag := closedPortFlagEquiv_left raw hleft hright index port
  change (closedShape raw hleft hright).portFlag
      (Fin.castAdd raw.right.length index)
      (Fin.cast (by simp [raw, closedShape, ShapeCode.closedMatching,
        closedVertexArity]) port) =
    dartEquiv raw ((raw.left.get index).ports.get (Fin.rev port), false)
    at hclosedFlag
  rw [hclosedFlag]
  rw [recoveredFlagEquiv_dart]
  let vertex := (labelledSideVertexEquiv code false).symm
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1
      index)
  have hvertex := recoveredVertexEquiv_left code hwell hclosed
    hbipartite index
  have hrow := recoveredLeftRow_get code hwell hclosed
    hbipartite index
  let rowCast : Fin (raw.left.get index).ports.length →
      Fin (recoverFalseRow code vertex).ports.length :=
    Fin.cast (congrArg (fun row => row.ports.length) hrow)
  have hget :
      (raw.left.get index).ports.get (Fin.rev port) =
        (recoverFalseRow code vertex).ports.get
          (Fin.rev (rowCast port)) := by
    have htransport : ∀ {e : ℕ} {first second : Row e}
        (heq : first = second) (p : Fin first.ports.length),
        first.ports.get (Fin.rev p) =
          second.ports.get
            (Fin.rev (Fin.cast
              (congrArg (fun row => row.ports.length) heq) p)) := by
      intro e first second heq p
      cases heq
      rfl
    exact htransport hrow port
  have hflag := recoveredFalseRow_flagRev code hwell hclosed
    hbipartite vertex (rowCast port)
  have hindex :
      (⟨(recoveredVertexEquiv code hwell hclosed hbipartite)
            (Fin.castAdd raw.right.length index),
          Fin.cast (recoveredLeftArity code hwell hclosed
            hbipartite index).symm port⟩ :
          Σ v : Fin code.shape.vertexCount, Fin (code.shape.arity v)) =
        ⟨vertex.val,
          Fin.cast (recoverFalseRow_ports_length code vertex)
            (rowCast port)⟩ := by
    have hsigma : ∀ {v w : Fin code.shape.vertexCount}
        (hv : v = w) (p : Fin (code.shape.arity v))
        (q : Fin (code.shape.arity w)),
        p.val = q.val →
          (⟨v, p⟩ : Σ v, Fin (code.shape.arity v)) = ⟨w, q⟩ := by
      intro v w hv p q hval
      cases hv
      exact congrArg (Sigma.mk v) (Fin.ext hval)
    apply hsigma hvertex
    simp [rowCast]
    exact (Fin.val_cast _ port).symm
  calc
    (recoveredDartFlagEquiv code hwell hclosed hbipartite)
        ((raw.left.get index).ports.get (Fin.rev port), false) =
      code.shape.portFlag vertex.val
        (Fin.cast (recoverFalseRow_ports_length code vertex)
          (rowCast port)) := by
        rw [hget]
        exact hflag
    _ = code.shape.portFlag
        ((recoveredVertexEquiv code hwell hclosed hbipartite)
          (Fin.castAdd raw.right.length index))
        (Fin.cast (recoveredLeftArity code hwell hclosed
          hbipartite index).symm port) := by
        exact (congrArg
          (fun p : Σ v : Fin code.shape.vertexCount,
            Fin (code.shape.arity v) =>
              code.shape.portFlag p.1 p.2) hindex).symm

/-- An ordered port of a recovered right vertex denotes its original
physical flag. -/
theorem recoveredDirectRight_portFlag
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).right.length)
    (port : Fin ((recoverClosedRawCode code hwell hclosed
      hbipartite).right.get index).ports.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    let F := recoveredFlagEquiv code hwell hclosed hbipartite
    let V := recoveredVertexEquiv code hwell hclosed hbipartite
    F ((closedShape raw hleft hright).portFlag
        (Fin.natAdd raw.left.length index)
        (Fin.cast (by simp [raw, closedShape, ShapeCode.closedMatching,
          closedVertexArity]) port)) =
      code.shape.portFlag
        (V (Fin.natAdd raw.left.length index))
        (Fin.cast (recoveredRightArity code hwell hclosed
          hbipartite index).symm port) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let F := recoveredFlagEquiv code hwell hclosed hbipartite
  let V := recoveredVertexEquiv code hwell hclosed hbipartite
  have hclosedFlag := closedPortFlagEquiv_right raw hleft hright index port
  change (closedShape raw hleft hright).portFlag
      (Fin.natAdd raw.left.length index)
      (Fin.cast (by simp [raw, closedShape, ShapeCode.closedMatching,
        closedVertexArity]) port) =
    dartEquiv raw ((raw.right.get index).ports.get (Fin.rev port), true)
    at hclosedFlag
  rw [hclosedFlag]
  rw [recoveredFlagEquiv_dart]
  let vertex := (labelledSideVertexEquiv code true).symm
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2
      index)
  have hvertex := recoveredVertexEquiv_right code hwell hclosed
    hbipartite index
  have hrow := recoveredRightRow_get code hwell hclosed
    hbipartite index
  let rowCast : Fin (raw.right.get index).ports.length →
      Fin (recoverTrueRow code hwell hclosed hbipartite vertex).ports.length :=
    Fin.cast (congrArg (fun row => row.ports.length) hrow)
  have hget :
      (raw.right.get index).ports.get (Fin.rev port) =
        (recoverTrueRow code hwell hclosed hbipartite vertex).ports.get
          (Fin.rev (rowCast port)) := by
    have htransport : ∀ {e : ℕ} {first second : Row e}
        (heq : first = second) (p : Fin first.ports.length),
        first.ports.get (Fin.rev p) =
          second.ports.get
            (Fin.rev (Fin.cast
              (congrArg (fun row => row.ports.length) heq) p)) := by
      intro e first second heq p
      cases heq
      rfl
    exact htransport hrow port
  have hflag := recoveredTrueRow_flagRev code hwell hclosed
    hbipartite vertex (rowCast port)
  have hindex :
      (⟨(recoveredVertexEquiv code hwell hclosed hbipartite)
            (Fin.natAdd raw.left.length index),
          Fin.cast (recoveredRightArity code hwell hclosed
            hbipartite index).symm port⟩ :
          Σ v : Fin code.shape.vertexCount, Fin (code.shape.arity v)) =
        ⟨vertex.val,
          Fin.cast (recoverTrueRow_ports_length code hwell hclosed hbipartite vertex)
            (rowCast port)⟩ := by
    have hsigma : ∀ {v w : Fin code.shape.vertexCount}
        (hv : v = w) (p : Fin (code.shape.arity v))
        (q : Fin (code.shape.arity w)),
        p.val = q.val →
          (⟨v, p⟩ : Σ v, Fin (code.shape.arity v)) = ⟨w, q⟩ := by
      intro v w hv p q hval
      cases hv
      exact congrArg (Sigma.mk v) (Fin.ext hval)
    apply hsigma hvertex
    simp [rowCast]
    exact (Fin.val_cast _ port).symm
  calc
    (recoveredDartFlagEquiv code hwell hclosed hbipartite)
        ((raw.right.get index).ports.get (Fin.rev port), true) =
      code.shape.portFlag vertex.val
        (Fin.cast (recoverTrueRow_ports_length code hwell hclosed hbipartite vertex)
          (rowCast port)) := by
        rw [hget]
        exact hflag
    _ = code.shape.portFlag
        ((recoveredVertexEquiv code hwell hclosed hbipartite)
          (Fin.natAdd raw.left.length index))
        (Fin.cast (recoveredRightArity code hwell hclosed
          hbipartite index).symm port) := by
        exact (congrArg
          (fun p : Σ v : Fin code.shape.vertexCount,
            Fin (code.shape.arity v) =>
              code.shape.portFlag p.1 p.2) hindex).symm

end Undec.Core.Holant.Bridge
