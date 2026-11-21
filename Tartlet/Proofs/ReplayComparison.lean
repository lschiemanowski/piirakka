import Tartlet.Proofs.ExactContextTracking

/-!
# Comparing types replayed in captured slots

The type of a captured expression can be replayed before we have an
exact formation witness for it. Reforming its lexical type supplies a
convertible type with formation evidence. This mediates comparisons
without changing either type's exact closure environments.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure ComparableType (context : SemanticContext n) (A : Value n) : Prop where
  stable : StableType context A
  replay : Value.Reevaluates context.values A A
  formed : ∃ B, TrackedType context B ∧ DiagonalTypeComparison context context A B

theorem TrackedType.comparable {context : SemanticContext n} {A : Value n} (type : TrackedType context A) :
    ComparableType context A :=
  ⟨type.stable, type.replay, ⟨A, type, DiagonalTypeComparison.identical type.stable⟩⟩

theorem ComparableType.compare {context : SemanticContext n} {A B : Value n}
    (left : ComparableType context A) (right : ComparableType context B)
    (computed : ContextComputation context) (agrees : Conversion.TypesAgree A B) :
    DiagonalTypeComparison context context A B := by
  obtain ⟨reformedLeft, leftType, leftComparison⟩ := left.formed
  obtain ⟨reformedRight, rightType, rightComparison⟩ := right.formed
  have leftAgrees := leftComparison.typesAgreeAtIdentity left.replay leftType.replay computed
  have rightAgrees := rightComparison.typesAgreeAtIdentity right.replay rightType.replay computed
  have reformedAgreement := leftAgrees.symm.trans (agrees.trans rightAgrees)
  have reformed : DiagonalTypeComparison context context reformedLeft reformedRight :=
    TrackedType.compare computed leftType rightType reformedAgreement
  have middle : DiagonalTypeComparison context context A reformedRight :=
    DiagonalTypeComparison.trans leftComparison reformed leftType.stable
  intro _ _ _ _ _ _ source target sourceReplay targetReplay
  exact DiagonalTypeComparison.trans middle rightComparison.symm rightType.stable
    source target sourceReplay targetReplay

theorem _root_.Tartlet.Semantics.Instantiates.comparableType {context : SemanticContext n}
    {source : SemanticContext slots} {env : Environment n slots} {type : Value slots} {A : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope source)
    (ambient : context.WellFormed) (expected : TrackedType source type) (replay : Value.Reevaluates env type A) :
    ComparableType context A := by
  obtain ⟨_, _, _, _, _, _, formed, revised, comparison, originalReplay, evaluated, _⟩ :=
    Instantiates.reformedType captured wellFormed ambient expected
  cases originalReplay.deterministic replay
  have saved := captured.trackedExact wellFormed ambient
  have revisedReplay := formed.evaluates.reevaluates evaluated saved.capture.original
  have checked := ((TypingDerivation.formation formed).verified wellFormed.tracked).comparisons
  have formedType := (saved.trackFormation ambient.trackedExact.computed formed checked evaluated).asType
  exact ⟨saved.capture.interpretType expected.stable replay, replay.factor replay saved.replay,
    ⟨_, formedType, saved.capture.compareTypes expected.stable revised.stable comparison replay revisedReplay⟩⟩

theorem InstantiatedSynthesis.comparableType {context : SemanticContext n} {a A : Value n}
    (synthesized : InstantiatedSynthesis context term a A) (ambient : context.WellFormed) :
    ComparableType context A := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, _, replay⟩ := synthesized
  exact captured.comparableType lexical ambient ((TypingDerivation.synth typed).verified lexical.tracked).output replay

theorem InstantiatedChecking.comparableType {context : SemanticContext n} {a A : Value n}
    (checked : InstantiatedChecking context term a A) (ambient : context.WellFormed) :
    ComparableType context A := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, _, replay⟩ := checked
  exact captured.comparableType lexical ambient typed.2.1 replay

theorem InstantiatedChecking.stableAtReplay {context : SemanticContext n} {a A : Value n}
    (checked : InstantiatedChecking context term a A) (ambient : context.WellFormed) :
    StableOperand context A a ∧ Value.Reevaluates context.values a a := by
  obtain ⟨_, _, _, _, _, lexical, captured, ⟨typed, expected, support⟩, run, replay⟩ := checked
  have compared := (TypingDerivation.check typed).verified ⟨lexical.tracked, expected, support⟩
  have saved := captured.trackedExact lexical ambient
  exact ⟨saved.capture.checked typed compared.comparisons expected.stable replay run, run.reevaluates run saved.replay⟩

/-- Convertible function types give convertible results at the same
    actual argument, using the supplied interpretation of that argument. -/
theorem ComparableType.piFibers {context : SemanticContext n} {A D a X : Value n} {C E : Closure n}
    (left : ComparableType context (.pi A C)) (right : ComparableType context (.pi D E))
    (compares : Conversion.TypesAgree (.pi A C) (.pi D E)) (computed : ContextComputation context)
    (argument : StableOperand context A a) (argReplay : Value.Reevaluates context.values a a)
    (applied : AppliesClosure C a X) :
    ∃ Y, AppliesClosure E a Y ∧ Conversion.TypesAgree X Y := by
  obtain ⟨_, _, together⟩ := left.compare right computed compares computed computed left.replay right.replay
  have replay := left.replay
  cases replay with
  | pi domainReplay _ =>
    obtain ⟨_, _, argumentType, member⟩ := StableOperand.at_replay argument computed domainReplay argReplay
    cases together with
    | pi domain fibers =>
      rename_i family
      have related := (InterpretedAt.holds_iff_shared argumentType domain (.inl rfl) id).mp member
      have atLeft := family.leftApplies related
      have atRight := family.rightApplies related
      rw [Closure.rename_id] at atLeft atRight
      cases applied.deterministic atLeft
      exact ⟨_, atRight, (family.fiber related).relation.typesAgree⟩

/-- A dependent pair projection can use the type recorded when the pair
    was checked, even when the projection uses a convertible Σ type. -/
theorem ComparableType.sigmaFibers {context : SemanticContext n} {A D a X : Value n} {C E : Closure n}
    (left : ComparableType context (.sigma A C)) (right : ComparableType context (.sigma D E))
    (compares : Conversion.TypesAgree (.sigma A C) (.sigma D E)) (computed : ContextComputation context)
    (argument : StableOperand context A a) (argReplay : Value.Reevaluates context.values a a)
    (applied : AppliesClosure C a X) :
    ∃ Y, AppliesClosure E a Y ∧ Conversion.TypesAgree X Y := by
  obtain ⟨_, _, together⟩ := left.compare right computed compares computed computed left.replay right.replay
  have replay := left.replay
  cases replay with
  | sigma domainReplay _ =>
    obtain ⟨_, _, argumentType, member⟩ := StableOperand.at_replay argument computed domainReplay argReplay
    cases together with
    | sigma domain fibers =>
      rename_i family
      have related := (InterpretedAt.holds_iff_shared argumentType domain (.inl rfl) id).mp member
      have atLeft := family.leftApplies related
      have atRight := family.rightApplies related
      rw [Closure.rename_id] at atLeft atRight
      cases applied.deterministic atLeft
      exact ⟨_, atRight, (family.fiber related).relation.typesAgree⟩

/-- Beta reduction recovers the typing of the saved body. The caller's
    exact Π type needs a comparison witness, which a replayed typing
    derivation supplies even before exact formation is established. -/
theorem InstantiatedChecking.betaAtReplayedType {context : SemanticContext n} {env : Environment n slots}
    {A D a X value : Value n} {C E : Closure n}
    (lambda : InstantiatedChecking context (.lam body) (.lam (.syntax env body)) (.pi D E))
    (caller : ComparableType context (.pi A C)) (types : Conversion.TypesAgree (.pi A C) (.pi D E))
    (argument : InstantiatedChecking context term a A) (ambient : context.WellFormed)
    (fiber : AppliesClosure C a X) (bodyRun : Evaluates (env.extend a) body value) :
    ∃ revised, ValidType context revised ∧ InstantiatedChecking context body value revised ∧
      Conversion.TypesAgree X revised := by
  have stored := lambda.comparableType ambient
  obtain ⟨stable, replay⟩ := argument.stableAtReplay ambient
  obtain ⟨_, opened, together⟩ :=
    caller.piFibers stored types ambient.trackedExact.computed stable replay fiber
  obtain ⟨_, valid, supplied, atDomain⟩ := argument.reformedDenotation ambient
  obtain ⟨_, result, checked, agrees⟩ := lambda.lambdaOrigin.beta ambient valid
    (atDomain.trans types.piDomains) supplied opened bodyRun
  exact ⟨_, result, checked, together.trans agrees⟩

/-- If computation produced a lambda whose checking is known, the
    application's actual beta step preserves typing up to conversion. -/
theorem InstantiatedSynthesis.betaWithCheckedFunction {context : SemanticContext n} {value type : Value n}
    {function argument : Term slots} {body : Term (savedSlots + 1)}
    (typing : InstantiatedSynthesis context (.app function argument) value type) (ambient : context.WellFormed)
    (closure : ∀ {f A C}, InstantiatedSynthesis context function f (.pi A C) →
      ∃ D E, Conversion.TypesAgree (.pi A C) (.pi D E) ∧ InstantiatedChecking context (.lam body) f (.pi D E)) :
    ∃ revised, ValidType context revised ∧ InstantiatedChecking context body value revised ∧
      Conversion.TypesAgree type revised := by
  obtain ⟨_, _, _, _, called, supplied, fiber, applied⟩ := typing.application ambient
  obtain ⟨domain, codomain, types, checked⟩ := closure called
  obtain ⟨_, _, saved, _, _, lexical, captured, lambda, run, replayed⟩ := checked
  cases run with
  | lam body =>
    have source : InstantiatedChecking context (.lam body) (.lam (.syntax saved body)) (.pi domain codomain) :=
      ⟨_, _, _, _, _, lexical, captured, lambda, .lam body, replayed⟩
    cases applied with
    | beta bodyRun =>
      exact source.betaAtReplayedType (called.comparableType ambient) types supplied ambient fiber bodyRun

end Tartlet.Proofs
