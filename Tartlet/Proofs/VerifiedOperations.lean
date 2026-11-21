import Tartlet.Proofs.VerifiedJudgments

/-!
# Checker operations with verified inputs

Evaluation uses a verified typing derivation. Read-back and dependent
application use the interpretation of the exact tracked operands at
the original assignment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem TrackedContext.evalSynth {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Synthesizes context expression term type) :
    ∃ value, Evaluates context.values term value ∧ TrackedOperand context type value := by
  have known := ((TypingDerivation.synth typing).verified tracked).comparisons
  obtain ⟨value, _, run, _, _⟩ := typing.relatedEvaluation known tracked.computed
  exact ⟨value, run, tracked.trackSynthesis typing known run⟩

theorem TrackedContext.evalCheck {context : SemanticContext n} {type : Value n}
    (tracked : TrackedContext context) (expected : TrackedType context type)
    (support : type.Supported context.Reflected) (typing : Checks context expression type term) :
    ∃ value, Evaluates context.values term value ∧ TrackedOperand context type value := by
  have known := ((TypingDerivation.check typing).verified ⟨tracked, expected, support⟩).comparisons
  obtain ⟨value, _, run, _, _⟩ := typing.relatedEvaluation known tracked.computed (expected.stable tracked.computed)
  exact ⟨value, run, tracked.trackCheck typing known expected run⟩

theorem TrackedType.readsType {context : SemanticContext n} {type : Value n}
    (tracked : TrackedType context type) (computed : ContextComputation context) : ∃ term, ReadsType type term := by
  obtain ⟨candidate, _, _⟩ := StableType.at_replay tracked.stable computed tracked.replay
  obtain ⟨term, _, read, _, _⟩ := candidate.typesAgree
  exact ⟨term, read⟩

theorem TrackedOperand.readsTerm {context : SemanticContext n} {type value : Value n}
    (tracked : TrackedOperand context type value) (computed : ContextComputation context) :
    ∃ term, ReadsTerm type value term := by
  obtain ⟨candidate, _, _, member⟩ :=
    StableOperand.at_replay tracked.stable computed tracked.typeReplay tracked.valueReplay
  obtain ⟨term, _, read, _, _⟩ := candidate.reifyAtIdentity member
  exact ⟨term, read⟩

theorem TrackedType.applyPi {context : SemanticContext n} {A a : Value n}
    (tracked : TrackedType context (.pi A C)) (argument : TrackedOperand context A a)
    (computed : ContextComputation context) :
    ∃ result, AppliesClosure C a result := by
  obtain ⟨_, _, model⟩ := StableType.at_replay tracked.stable computed tracked.replay
  obtain ⟨_, _, argModel, member⟩ :=
    StableOperand.at_replay argument.stable computed argument.typeReplay argument.valueReplay
  cases model with
  | pi domain _fibers =>
    rename_i family
    have args := (InterpretedAt.holds_iff_shared argModel domain (.inl rfl) id).mp member
    have applied := family.leftApplies args
    rw [Closure.rename_id] at applied
    exact ⟨_, applied⟩

theorem TrackedType.applySigma {context : SemanticContext n} {A a : Value n}
    (tracked : TrackedType context (.sigma A C)) (argument : TrackedOperand context A a)
    (computed : ContextComputation context) :
    ∃ result, AppliesClosure C a result := by
  obtain ⟨_, _, model⟩ := StableType.at_replay tracked.stable computed tracked.replay
  obtain ⟨_, _, argModel, member⟩ :=
    StableOperand.at_replay argument.stable computed argument.typeReplay argument.valueReplay
  cases model with
  | sigma domain _fibers =>
    rename_i family
    have args := (InterpretedAt.holds_iff_shared argModel domain (.inl rfl) id).mp member
    have applied := family.leftApplies args
    rw [Closure.rename_id] at applied
    exact ⟨_, applied⟩

theorem TrackedType.openPiAtConvertible {context : SemanticContext n} {domain actualDomain : Value n}
    (function : TrackedType context (.pi actualDomain codomain)) (expected : TrackedType context domain)
    (agreement : Conversion.TypesAgree actualDomain domain) (computed : ContextComputation context) :
    ∃ result, AppliesClosure codomain.weaken domain.freshNeutral result := by
  obtain ⟨_, actual, _, _⟩ := function.piParts
  have inner := computed.bindStable expected.stable expected.replay
  have shifted : TrackedType (context.bind domain) (.pi actualDomain.weaken codomain.weaken) :=
    function.weakenAcross computed rfl rfl
  have domainType : TrackedType (context.bind domain) actualDomain.weaken :=
    actual.weakenAcross computed rfl rfl
  have comparison : DiagonalTypeComparison (context.bind domain) (context.bind domain) domain.weaken actualDomain.weaken :=
    DiagonalTypeComparison.weakenBinding (TrackedType.compare computed expected actual agreement.symm)
  exact shifted.applyPi ((TrackedOperand.fresh expected.replay).convert domainType.stable domainType.replay comparison) inner

theorem TrackedContext.openPiAtFresh {context : SemanticContext n} {A : Value n} {C : Closure n}
    (tracked : TrackedContext context) (function : TrackedType context (.pi A C))
    (support : (Value.pi A C).Supported context.Reflected) :
    ∃ result, AppliesClosure C.weaken A.freshNeutral result ∧
      TrackedContext (context.bind A) ∧ TrackedType (context.bind A) result ∧ result.Supported (context.bind A).Reflected := by
  obtain ⟨_, domain, _, _⟩ := function.piParts
  have inner := tracked.computed.bindStable domain.stable domain.replay
  have shifted : TrackedType (context.bind A) (.pi A.weaken C.weaken) :=
    function.weakenAcross tracked.computed rfl rfl
  obtain ⟨result, opened⟩ := shifted.applyPi (TrackedOperand.fresh domain.replay) inner
  exact ⟨result, opened, tracked.openPiInput function support opened⟩

end Tartlet.Proofs
