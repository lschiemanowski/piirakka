import Tartlet.Proofs.MotiveOrigins

/-!
# Applying operands with typing origins

The stable interpretation describes all substitutions. The two
identity replays identify the exact operand seen by the evaluator in
the original context. A computed application retains both kinds of
evidence for its result.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure TrackedOperand (context : SemanticContext n) (type value : Value n) : Prop where
  stable : StableOperand context type value
  origin : RuntimeOrigin context type value
  typeReplay : Value.Reevaluates context.values type type
  valueReplay : Value.Reevaluates context.values value value

theorem TrackedOperand.replay {context : SemanticContext n} {A a : Value n}
    (tracked : TrackedOperand context A a) : OperandReplay context A a :=
  ⟨tracked.typeReplay, tracked.valueReplay⟩

theorem CheckedInCapture.track {context : SemanticContext n} {env : Environment n slots}
    (evaluated : CheckedInCapture context env term value type)
    (origin : RuntimeOrigin context type value) : TrackedOperand context type value := by
  have stable : StableOperand context type value := evaluated.stableOperand
  cases evaluated with
  | checked _ fixed _ _ _ _ typeReplay run =>
    exact ⟨stable, origin, typeReplay.factor typeReplay fixed, run.reevaluates run fixed⟩

theorem SynthesizedInCapture.track {context : SemanticContext n} {env : Environment n slots}
    (evaluated : SynthesizedInCapture context env term value type)
    (origin : RuntimeOrigin context type value) : TrackedOperand context type value := by
  have stable : StableOperand context type value := evaluated.stableOperand
  cases evaluated with
  | synthesized _ fixed _ _ _ typeReplay run =>
    exact ⟨stable, origin, typeReplay.factor typeReplay fixed, run.reevaluates run fixed⟩

theorem TrackedOperand.convert {context : SemanticContext n} {A B value : Value n}
    (tracked : TrackedOperand context A value)
    (expected : StableType context B) (typeReplay : Value.Reevaluates context.values B B)
    (comparison : DiagonalTypeComparison context context A B) : TrackedOperand context B value :=
  ⟨StableOperand.convert tracked.stable expected comparison,
    .converted tracked.origin (StableOperand.type tracked.stable) expected comparison,
    typeReplay, tracked.valueReplay⟩

theorem TrackedOperand.piComputes {context : SemanticContext n} {A f a : Value n}
    (function : TrackedOperand context (.pi A C) f) (argument : TrackedOperand context A a)
    (computed : ContextComputation context) :
    ∃ resultType result, AppliesClosure C a resultType ∧ Applies f a result := by
  obtain ⟨_, _, modeled, member⟩ :=
    StableOperand.at_replay function.stable computed function.typeReplay function.valueReplay
  obtain ⟨_, _, argModel, argMember⟩ :=
    StableOperand.at_replay argument.stable computed argument.typeReplay argument.valueReplay
  cases modeled with
  | pi domain _fibers =>
    rename_i family
    have args := (InterpretedAt.holds_iff_shared argModel domain (.inl rfl) id).mp argMember
    have atArg := family.leftApplies args
    rw [Closure.rename_id] at atArg
    obtain ⟨_, _, applied, _, _⟩ := RelatedCandidate.pi_apply member args
    exact ⟨_, _, atArg, applied⟩

theorem TrackedOperand.application {context : SemanticContext n} {A f a B value : Value n}
    (function : TrackedOperand context (.pi A C) f) (argument : TrackedOperand context A a)
    (computed : ContextComputation context) (fiber : AppliesClosure C a B) (run : Applies f a value)
    (bodyOrigin : ∀ {slots} {env : Environment n slots} {body type}
      {bodyRun : Evaluates (env.extend a) body value},
      EvaluationTrace.Child (.term bodyRun) (.application run) →
      CheckedInCapture context (env.extend a) body value type → RuntimeOrigin context type value) :
    TrackedOperand context B value := by
  have type : StableType context (.pi A C) := StableOperand.type function.stable
  have origin : RuntimeOrigin context B value := by
    cases run with
    | beta executed =>
      exact function.origin.betaApplication type argument.stable argument.origin
        argument.valueReplay computed fiber executed (bodyOrigin (.betaBody (body := executed)))
    | neutral storedFiber =>
      exact function.origin.blockedApplication type argument.stable argument.origin argument.valueReplay fiber storedFiber
  have typeReplay : Value.Reevaluates context.values B B := by
    cases function.typeReplay with
    | pi _ closure => exact fiber.reevaluates fiber (.lam closure) argument.valueReplay
  exact ⟨StableOperand.apply function.stable argument.stable fiber run, origin, typeReplay,
    run.reevaluates run function.valueReplay argument.valueReplay⟩

theorem _root_.Tartlet.Semantics.FormsFamily.stableOperand {source : SemanticContext n}
    (formed : FormsFamily source expression A term M level)
    (comparisons : LocalComparisons (.motive formed)) (domain : StableType source A) :
    StableOperand source (.pi A (.constant (.universe level))) M := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, left, right, member⟩ := formed.relatedEvaluation comparisons sub (domain sub)
  exact ⟨_, _, formed.evaluates.reevaluates left sub.leftReevaluation,
    formed.evaluates.reevaluates right sub.rightReevaluation, member⟩

theorem StableCapture.trackMotive {source : SemanticContext slots} {context : SemanticContext n}
    {env : Environment n slots}
    (capture : StableCapture source context env)
    (fixed : Environment.Reevaluates context.values env env)
    (saved : OriginEnvironment (RuntimeOrigin context) source env)
    (formed : FormsFamily source expression A term F level)
    (known : LocalComparisons (.motive formed))
    (domain : StableType source A) (replay : Value.Reevaluates env A D)
    (run : Evaluates env term value) (computed : ContextComputation context)
    (origin : ∀ {type}, SynthesizedInCapture context env term value type → RuntimeOrigin context type value) :
    TrackedOperand context (.pi D (.constant (.universe level))) value :=
  ⟨capture.operand (formed.stableOperand known domain) (.pi replay (.syntax (.extend .empty .universe)))
      (formed.evaluates.reevaluates run capture.original),
    capture.motiveOrigin fixed saved formed known domain replay run computed origin,
    .pi (replay.factor replay fixed) (.syntax (.extend .empty .universe)),
    run.reevaluates run fixed⟩

theorem StableOperand.motiveApplies {context : SemanticContext n} {A a F : Value n}
    (motive : StableOperand context (.pi A (.constant (.universe level))) F)
    (argument : StableOperand context A a) (computed : ContextComputation context)
    (atDomain : Value.Reevaluates context.values A A)
    (atArgument : Value.Reevaluates context.values a a)
    (atMotive : Value.Reevaluates context.values F F) :
    ∃ result, Applies F a result := by
  obtain ⟨relation, bound, domain, arg⟩ := StableOperand.at_replay argument computed atDomain atArgument
  have motiveType : Value.Reevaluates context.values (.pi A (.constant (.universe level)))
      (.pi A (.constant (.universe level))) := .pi atDomain (.syntax (.extend .empty .universe))
  obtain ⟨_, _, former, member⟩ := StableOperand.at_replay motive computed motiveType atMotive
  have modeled : InterpretedAt .standard (max bound (level + 1))
      (relation.pi (motiveCodomains .standard level relation)) :=
    .pi (domain.raise (Nat.le_max_left _ _))
      (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
  cases former.unique modeled
  obtain ⟨_, _, applied, _, _⟩ := RelatedCandidate.pi_apply member arg
  exact ⟨_, applied⟩

theorem TrackedOperand.motiveApplies {context : SemanticContext n} {A a F : Value n}
    (motive : TrackedOperand context (.pi A (.constant (.universe level))) F)
    (argument : TrackedOperand context A a) (computed : ContextComputation context) :
    ∃ result, Applies F a result :=
  StableOperand.motiveApplies motive.stable argument.stable computed
    argument.typeReplay argument.valueReplay motive.valueReplay

theorem TrackedOperand.zero {context : SemanticContext n} : TrackedOperand context .nat .zero :=
  ⟨StableOperand.zero, .terminal .zero, .nat, .zero⟩

end Tartlet.Proofs
