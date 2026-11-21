import Tartlet.Proofs.OriginWeakening

/-!
# Opening the origins of type codes

A type code comes with an interpretation and can be replayed at its
original value. When read-back opens a dependent type, the family
origin tracks the resulting type, including for the synthetic
codomains in the natural-induction step type.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- The introduction or blocked spine of a type code determines the
    universe in which the read-back must form. Conversion preserves
    this level because two convertible universes have equal indices. -/
inductive TypeCodeOrigin (context : SemanticContext n) : Nat → Value n → Prop where
  | terminal : TerminalOrigin (.universe level) A → TypeCodeOrigin context level A
  | pi (domain : StableOperand context (.universe i) A)
      (code : RuntimeOrigin context (.universe i) A)
      (family : CodeFamilyOrigin context (RuntimeOrigin context) A C j) :
      TypeCodeOrigin context (max i j) (.pi A C)
  | sigma (domain : StableOperand context (.universe i) A)
      (code : RuntimeOrigin context (.universe i) A)
      (family : CodeFamilyOrigin context (RuntimeOrigin context) A C j) :
      TypeCodeOrigin context (max i j) (.sigma A C)
  | equality (carrier : StableOperand context (.universe i) A)
      (code : RuntimeOrigin context (.universe i) A)
      (first : RuntimeOrigin context A a) (last : RuntimeOrigin context A b) :
      TypeCodeOrigin context i (.eq A a b)
  | neutral (spine : SpineOrigin context (.universe i) head)
      (stable : StableOperand context (.universe i) (.neutral (.universe i) head))
      (replay : OperandReplay context (.universe i) (.neutral (.universe i) head))
      (operands : RuntimeSpine context head) :
      TypeCodeOrigin context i (.neutral (.universe i) head)

theorem RuntimeOrigin.typeCode {context : SemanticContext n} {type value : Value n}
    (origin : RuntimeOrigin context type value) (computed : ContextComputation context)
    (replay : Value.Reevaluates context.values type (.universe i)) : TypeCodeOrigin context i value :=
  match origin with
  | .terminal tag => by cases tag <;> cases replay <;> exact .terminal (by constructor)
  | .piCode stable domain family => by cases replay; exact .pi stable domain family
  | .sigmaCode stable domain family => by cases replay; exact .sigma stable domain family
  | .equalityCode stable carrier first last => by cases replay; exact .equality stable carrier first last
  | .neutral spine stable exactReplay operands => by
    cases replay.deterministic exactReplay.type
    exact .neutral spine stable exactReplay operands
  | .lambda _ => by cases replay
  | .pair .. => by cases replay
  | .successor _ => by cases replay
  | .same _ => by cases replay
  | .converted prior actual _ comparison => by
    obtain ⟨_, _, _, _, oldReplay, _, _⟩ := actual computed
    obtain ⟨joint, _, _⟩ := comparison computed computed oldReplay replay
    cases (RigidType.universe i).eq_of_agrees joint.typesAgree.symm
    exact prior.typeCode computed oldReplay
termination_by structural origin

structure TrackedType (context : SemanticContext n) (type : Value n) : Prop where
  stable : StableType context type
  origin : ∃ level, RuntimeOrigin context (.universe level) type
  replay : Value.Reevaluates context.values type type

theorem TrackedOperand.asType {context : SemanticContext n} {type : Value n}
    (code : TrackedOperand context (.universe level) type) : TrackedType context type :=
  ⟨StableOperand.code code.stable, ⟨level, code.origin⟩, code.valueReplay⟩

theorem TrackedType.universe {context : SemanticContext n} (level : Nat) :
    TrackedType context (.universe level) :=
  ⟨fun _ => ⟨_, _, (universeCodeAt .standard level).relation, level + 1, .universe, .universe,
     .sort (Nat.lt_succ_self level)⟩, ⟨_, .terminal (.universe level)⟩, .universe⟩

theorem TrackedOperand.successor {context : SemanticContext n} {k : Value n}
    (number : TrackedOperand context .nat k) : TrackedOperand context .nat (.add1 k) := by
  refine ⟨?_, .successor number.origin, .nat, .add1 number.valueReplay⟩
  intro _ _ _ _ _ sub
  obtain ⟨_, _, left, right, members⟩ := number.stable sub
  have related : RelatedNaturals _ _ := members.member .nat .nat (.nat (level := 0))
  exact ⟨_, _, .add1 left, .add1 right, _, _, RelatedCandidate.nat, 0, .nat, .nat, .nat, .add1 related⟩

private theorem TrackedOperand.naturalMotive {context : SemanticContext n} {M : Value n}
    (stable : StableOperand context (.pi .nat (.constant (.universe level))) M)
    (origin : RuntimeOrigin context (.pi .nat (.constant (.universe level))) M)
    (replay : Value.Reevaluates context.values M M) :
    TrackedOperand context (.pi .nat (.constant (.universe level))) M :=
  ⟨stable, origin, .pi .nat (.syntax (.extend .empty .universe)), replay⟩

theorem TrackedOperand.applyAsMotive {context : SemanticContext n} {D F a B : Value n}
    (motive : TrackedOperand context (.pi D (.constant (.universe level))) F)
    (argument : TrackedOperand context D a) (computed : ContextComputation context) (run : Applies F a B) :
    TrackedOperand context (.universe level) B :=
  motive.application argument computed (.beta (.var 1)) run
    (fun {_ _ _ _ bodyRun} _ => (Evaluates.termOrigins computed bodyRun).check)

private theorem CodeFamilyOrigin.applyAtLevel {context : SemanticContext n} {D a B : Value n}
    (family : CodeFamilyOrigin context (RuntimeOrigin context) D closure level)
    (closureReplay : Closure.Reevaluates context.values closure closure)
    (argument : TrackedOperand context D a) (computed : ContextComputation context)
    (run : AppliesClosure closure a B) :
    TrackedType context B ∧ RuntimeOrigin context (.universe level) B := by
  cases family with
  | formed capture fixed saved domain replay body comparisons =>
    cases run with
    | beta evaluated =>
      have tracked := (SynthesizedInCapture.fromFormation
        (capture.bind domain replay argument.stable) (.extend fixed argument.valueReplay)
        (saved.bind replay argument.origin) body comparisons evaluated).trackEvaluation computed
      exact ⟨tracked.asType, tracked.origin⟩
  | «universe» i =>
    have exactRun : AppliesClosure (.constant (.universe i : Value n)) a (.universe i) := .beta (.var 1)
    cases run.deterministic exactRun
    exact ⟨TrackedType.universe i, .terminal (.universe i)⟩
  | inductionStep motive origin =>
    have stable : StableType context _ :=
      StableType.piFiber (fun sub => (motive sub).inductionStep) argument.stable run
    have replay := run.reevaluates run (.lam closureReplay) argument.valueReplay
    cases closureReplay with
    | «syntax» captured =>
      cases captured with
      | extend _ fixedMotive =>
        cases run with
        | beta evaluated =>
          cases evaluated with
          | pi _ domainEval =>
            cases domainEval with
            | app fn number applied =>
              cases fn
              cases number
              have tracked := TrackedOperand.naturalMotive motive origin fixedMotive
              have domain := tracked.applyAsMotive argument computed applied
              have code := RuntimeOrigin.piCode domain.stable domain.origin
                (.inductionHypothesis motive origin argument.stable argument.origin applied)
              simpa only [Nat.max_self] using And.intro
                (show TrackedType context _ from ⟨stable, ⟨_, code⟩, replay⟩) code
  | inductionHypothesis motive origin number numberOrigin atPredecessor =>
    cases closureReplay with
    | «syntax» captured =>
      cases captured with
      | extend saved fixedNumber =>
        cases saved with
        | extend _ fixedMotive =>
          cases run with
          | beta evaluated =>
            cases evaluated with
            | app fn input applied =>
              cases fn
              cases input with
              | add1 predecessor =>
                cases predecessor
                have tracked := TrackedOperand.naturalMotive motive origin fixedMotive
                have pred : TrackedOperand context .nat _ := ⟨number, numberOrigin, .nat, fixedNumber⟩
                have result := tracked.applyAsMotive pred.successor computed applied
                exact ⟨result.asType, result.origin⟩

/-- Applying a code family at an actually evaluated argument preserves
    the typing origin of the resulting type. -/
theorem CodeFamilyOrigin.apply {context : SemanticContext n} {D a B : Value n}
    (family : CodeFamilyOrigin context (RuntimeOrigin context) D closure level)
    (closureReplay : Closure.Reevaluates context.values closure closure)
    (argument : TrackedOperand context D a) (computed : ContextComputation context)
    (run : AppliesClosure closure a B) : TrackedType context B :=
  (family.applyAtLevel closureReplay argument computed run).1

/-- Opening a family at a fresh variable preserves its codomain universe,
    which is needed to re-form a quoted type at the original level. -/
theorem CodeFamilyOrigin.openAtFreshAtLevel {context : SemanticContext n} {A : Value n}
    (family : CodeFamilyOrigin context (RuntimeOrigin context) A closure level)
    (closureReplay : Closure.Reevaluates context.values closure closure)
    (domainStable : StableType context A) (domainReplay : Value.Reevaluates context.values A A)
    (computed : ContextComputation context) (run : AppliesClosure closure.weaken A.freshNeutral B) :
    TrackedType (context.bind A) B ∧ RuntimeOrigin (context.bind A) (.universe level) B := by
  have shifted := (Value.Reevaluates.lam closureReplay).extendScope A.freshNeutral
  cases shifted with
  | lam revised =>
    exact (family.weakenAcross computed rfl rfl).applyAtLevel revised (TrackedOperand.fresh domainReplay)
      (computed.bindStable domainStable domainReplay) run

theorem CodeFamilyOrigin.openAtFresh {context : SemanticContext n} {A : Value n}
    (family : CodeFamilyOrigin context (RuntimeOrigin context) A closure level)
    (closureReplay : Closure.Reevaluates context.values closure closure)
    (domainStable : StableType context A) (domainReplay : Value.Reevaluates context.values A A)
    (computed : ContextComputation context) (run : AppliesClosure closure.weaken A.freshNeutral B) :
    TrackedType (context.bind A) B :=
  (family.openAtFreshAtLevel closureReplay domainStable domainReplay computed run).1

theorem TrackedType.piParts {context : SemanticContext n} {A : Value n}
    (type : TrackedType context (.pi A C)) :
    ∃ level, TrackedType context A ∧ CodeFamilyOrigin context (RuntimeOrigin context) A C level ∧
      Closure.Reevaluates context.values C C := by
  obtain ⟨_, origin⟩ := type.origin
  obtain ⟨i, j, stable, fromCode, family⟩ := origin.piView
  cases type.replay with
  | pi domain body => exact ⟨j, ⟨StableOperand.code stable, ⟨i, fromCode⟩, domain⟩, family, body⟩

theorem TrackedType.sigmaParts {context : SemanticContext n} {A : Value n}
    (type : TrackedType context (.sigma A C)) :
    ∃ level, TrackedType context A ∧ CodeFamilyOrigin context (RuntimeOrigin context) A C level ∧
      Closure.Reevaluates context.values C C := by
  obtain ⟨_, origin⟩ := type.origin
  obtain ⟨i, j, stable, fromCode, family⟩ := origin.sigmaView
  cases type.replay with
  | sigma domain body => exact ⟨j, ⟨StableOperand.code stable, ⟨i, fromCode⟩, domain⟩, family, body⟩

theorem TrackedType.equalityParts {context : SemanticContext n} {A a b : Value n}
    (type : TrackedType context (.eq A a b)) :
    TrackedType context A ∧ TrackedOperand context A a ∧ TrackedOperand context A b := by
  obtain ⟨_, origin⟩ := type.origin
  obtain ⟨i, stable, fromCode, left, right⟩ := origin.equalityView
  cases type.replay with
  | eq carrier start finish =>
    exact ⟨⟨StableOperand.code stable, ⟨i, fromCode⟩, carrier⟩,
      ⟨StableType.equalityLeft type.stable, left, carrier, start⟩,
      ⟨StableType.equalityRight type.stable, right, carrier, finish⟩⟩

theorem TrackedOperand.pairFields {context : SemanticContext n} {A p a B b : Value n}
    (pair : TrackedOperand context (.sigma A C) p)
    (first : ProjectsFirst p a) (fiber : AppliesClosure C a B) (second : ProjectsSecond p b) :
    TrackedOperand context A a ∧ TrackedOperand context B b := by
  obtain ⟨firstStable, secondStable⟩ := StableOperand.sigmaFields pair.stable first fiber second
  have firstReplay := first.reevaluates first pair.valueReplay
  have secondReplay := second.reevaluates second pair.valueReplay
  cases pair.typeReplay with
  | sigma domain closure =>
    exact ⟨⟨firstStable, pair.origin.projectFirst (StableOperand.type pair.stable) first, domain, firstReplay⟩,
      ⟨secondStable, pair.origin.projectSecond pair.stable first fiber second,
        fiber.reevaluates fiber (.lam closure) firstReplay, secondReplay⟩⟩

theorem TrackedOperand.projectFirst {context : SemanticContext n} {A p a : Value n}
    (pair : TrackedOperand context (.sigma A C) p) (first : ProjectsFirst p a) :
    TrackedOperand context A a := by
  have firstReplay := first.reevaluates first pair.valueReplay
  cases pair.typeReplay with
  | sigma domain _ =>
    exact ⟨StableOperand.projectFirst pair.stable first,
      pair.origin.projectFirst (StableOperand.type pair.stable) first, domain, firstReplay⟩

theorem TrackedType.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {type addedType : Value n} {added : Value (n + 1)}
    (tracked : TrackedType context type) (computed : ContextComputation context)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added) :
    TrackedType extended type.weaken := by
  obtain ⟨level, origin⟩ := tracked.origin
  refine ⟨StableType.weakenAcross tracked.stable types values, ⟨level, origin.weakenAcross computed types values⟩, ?_⟩
  rw [values]
  exact tracked.replay.extendScope added

theorem TrackedType.nat {context : SemanticContext n} : TrackedType context .nat :=
  ⟨fun _ => RelatedTypeAt.nat, ⟨0, .terminal .nat⟩, .nat⟩

theorem TrackedType.absurd {context : SemanticContext n} : TrackedType context .absurd :=
  ⟨fun _ => RelatedTypeAt.absurd, ⟨0, .terminal .absurd⟩, .absurd⟩

theorem TrackedOperand.inductionStepType {context : SemanticContext n} {F : Value n}
    (motive : TrackedOperand context (.pi .nat (.constant (.universe level))) F) :
    TrackedType context (indNatStepType F) := by
  have natCode : StableOperand context (.universe 0) .nat := by
    intro _ _ _ _ _ _
    exact ⟨_, _, .nat, .nat, _, _, _, 1, .universe, .universe, .sort (Nat.lt_succ_self 0),
      (universeCodeAt_holds .standard 0 id .nat .nat).mpr ⟨RelatedCandidate.nat, .nat⟩⟩
  exact ⟨fun sub => (motive.stable sub).inductionStep,
    ⟨max 0 level, .piCode natCode (.terminal .nat) (.inductionStep motive.stable motive.origin)⟩,
    RelatedMotive.stepTypeReplay motive.valueReplay⟩

end Tartlet.Proofs
