import Tartlet.Proofs.TypeCodeOrigins

/-!
# Following typing origins through read-back

Each recursive read-back call receives the evidence for the exact
semantic object it reads. Opening a function builds a modeled context
with its fresh variable. Reading a blocked operand uses the original
stored type and value together with their identity replays.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def QuoteDerivation.Evidence : QuoteDerivation → Prop
  | @QuoteDerivation.type _ value _ context _ =>
    ContextComputation context ∧ TrackedType context value
  | @QuoteDerivation.term _ expected value _ context _ =>
    ContextComputation context ∧ TrackedOperand context expected value
  | @QuoteDerivation.neutral _ head _ context _ =>
    ContextComputation context ∧ ∃ stored, SpineOrigin context stored head ∧ RuntimeSpine context head

private theorem TrackedOperand.withReplay {context : SemanticContext n} {A a : Value n}
    (stable : StableOperand context A a) (origin : RuntimeOrigin context A a)
    (replay : OperandReplay context A a) : TrackedOperand context A a :=
  ⟨stable, origin, replay.type, replay.value⟩

theorem QuoteDerivation.Child.evidence (edge : Child child parent) (known : parent.Evidence) :
    child.Evidence := by
  cases edge with
  | piDomain =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨_, domain, _, _⟩ := tracked.piParts
    exact ⟨computed, domain⟩
  | piBody =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨_, domain, family, replay⟩ := tracked.piParts
    exact ⟨computed.bindStable domain.stable domain.replay,
      family.openAtFresh replay domain.stable domain.replay computed (by assumption)⟩
  | sigmaDomain =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨_, domain, _, _⟩ := tracked.sigmaParts
    exact ⟨computed, domain⟩
  | sigmaBody =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨_, domain, family, replay⟩ := tracked.sigmaParts
    exact ⟨computed.bindStable domain.stable domain.replay,
      family.openAtFresh replay domain.stable domain.replay computed (by assumption)⟩
  | equalityCarrier =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, tracked.equalityParts.1⟩
  | equalityLeft =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, tracked.equalityParts.2.1⟩
  | equalityRight =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, tracked.equalityParts.2.2⟩
  | successor =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, tracked.predecessor⟩
  | universeCode =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, tracked.asType⟩
  | functionBody =>
    obtain ⟨computed, tracked⟩ := known
    have replay := tracked.typeReplay
    cases replay with
    | pi domain _ =>
      exact ⟨computed.bindStable (StableType.piDomain (StableOperand.type tracked.stable)) domain,
        tracked.openFunction computed (by assumption) (by assumption)⟩
  | pairHead =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, (tracked.pairFields (by assumption) (by assumption) (by assumption)).1⟩
  | pairTail =>
    obtain ⟨computed, tracked⟩ := known
    exact ⟨computed, (tracked.pairFields (by assumption) (by assumption) (by assumption)).2⟩
  | typeNeutral =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨_, origin⟩ := tracked.origin
    obtain ⟨quoted, _, _, operands⟩ := origin.neutralView
    exact ⟨computed, _, quoted.spine, operands⟩
  | termNeutral | termAbsurd =>
    obtain ⟨computed, tracked⟩ := known
    obtain ⟨quoted, _, _, operands⟩ := tracked.origin.neutralView
    exact ⟨computed, _, quoted.spine, operands⟩
  | appHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | app head _ _ _ =>
      cases operands with
      | app runtimeHead _ _ => exact ⟨computed, _, head, runtimeHead⟩
  | appOperand =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | app _ _ stable _ =>
      cases operands with
      | app _ origin replay => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | carHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | car head _ =>
      cases operands with
      | car runtimeHead => exact ⟨computed, _, head, runtimeHead⟩
  | cdrHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | cdr head _ _ =>
      cases operands with
      | cdr runtimeHead => exact ⟨computed, _, head, runtimeHead⟩
  | absurdHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indAbsurd head _ _ =>
      cases operands with
      | indAbsurd runtimeHead _ _ => exact ⟨computed, _, head, runtimeHead⟩
  | absurdOperand =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indAbsurd _ _ stable =>
      cases operands with
      | indAbsurd _ origin replay => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | inductionHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indNat head _ _ _ _ _ _ =>
      cases operands with
      | indNat runtimeHead _ _ _ _ _ _ => exact ⟨computed, _, head, runtimeHead⟩
  | inductionMotive =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indNat _ _ stable _ _ _ _ =>
      cases operands with
      | indNat _ origin replay _ _ _ _ => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | inductionBase =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indNat _ _ _ stable _ _ _ =>
      cases operands with
      | indNat _ _ _ origin replay _ _ => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | inductionStep =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | indNat _ _ _ _ stable _ _ =>
      cases operands with
      | indNat _ _ _ _ _ origin replay => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | transportHead =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | replace head _ _ _ _ _ =>
      cases operands with
      | replace runtimeHead _ _ _ _ => exact ⟨computed, _, head, runtimeHead⟩
  | transportMotive =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | replace _ _ stable _ _ _ =>
      cases operands with
      | replace _ origin replay _ _ => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩
  | transportBase =>
    obtain ⟨computed, _, spine, operands⟩ := known
    cases spine with
    | replace _ _ _ stable _ _ =>
      cases operands with
      | replace _ _ _ origin replay => exact ⟨computed, TrackedOperand.withReplay stable origin replay⟩

theorem QuoteDerivation.Descendant.evidence {leaf top : QuoteDerivation}
    (path : Descendant leaf top) (known : top.Evidence) : leaf.Evidence := by
  induction path with
  | root => exact known
  | within edge _ inner => exact inner (edge.evidence known)

/-- Evidence for a quoted value gives the stored origins at every
    blocked subread that participates in conversion. -/
theorem QuotedSpineOrigins.ofEvidence {root : QuoteDerivation} (known : root.Evidence) : QuotedSpineOrigins root where
  code := by
    intro _ _ _ _ _ read path
    obtain ⟨_, tracked⟩ := path.evidence known
    obtain ⟨_, origin⟩ := tracked.origin
    exact (origin.neutralView).1.spine
  term := by
    intro _ _ _ _ _ _ read spine path _
    obtain ⟨_, tracked⟩ := path.evidence known
    exact (tracked.origin.neutralView).1

end Tartlet.Proofs
