import Tartlet.Proofs.ContextComputation
import Tartlet.Proofs.ContextSupport
import Tartlet.Proofs.DiagonalComparison

/-!
# Interpreting captured environments

A capture instantiates a source typing context with values in an ambient
context. It replays the source slots, and each substitution that models
the ambient context gives a pair of captures that model the source.
This lets the typing of a closure's body justify its computed value.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure StableCapture (source : SemanticContext slots) (ambient : SemanticContext n)
    (capture : Environment n slots) : Prop where
  original : Environment.Reevaluates capture source.values capture
  replay : ∀ {m} {s t leftEnv rightEnv : Environment m n},
    RelatedSubstitution .standard ambient s t leftEnv rightEnv →
    ∃ left right, Environment.Reevaluates s capture left ∧ Environment.Reevaluates t capture right ∧
      RelatedSubstitution .standard source left right left right

theorem StableCapture.empty {ambient : SemanticContext n} :
    StableCapture .empty ambient .empty :=
  ⟨.empty, fun _ => ⟨_, _, .empty, .empty, .empty⟩⟩

theorem StableCapture.identitySupported {context : SemanticContext n}
    (replay : Environment.Reevaluates context.values context.values context.values)
    (values : context.values.Supported context.Reflected)
    (types : context.types.Supported context.Reflected) :
    StableCapture context context context.values :=
  ⟨replay, fun sub => ⟨_, _, sub.leftReevaluation, sub.rightReevaluation, sub.useValues values types⟩⟩

theorem StableCapture.identity {context : SemanticContext n}
    (wellFormed : context.WellFormed) :
    StableCapture context context context.values :=
  identitySupported wellFormed.replays.1 wellFormed.supported.1 wellFormed.supported.2

/-- If the captured slots replay to themselves at the identity
    substitution, those exact slots model the source context. -/
theorem StableCapture.atIdentity {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} (captured : StableCapture source ambient capture)
    (computed : ContextComputation ambient) (fixed : Environment.Reevaluates ambient.values capture capture) :
    RelatedSubstitution .standard source capture capture capture capture := by
  obtain ⟨_, _, left, right, instantiated⟩ := captured.replay computed
  cases fixed.deterministic left
  cases fixed.deterministic right
  exact instantiated

theorem StableCapture.weakenAcross {source : SemanticContext slots} {ambient : SemanticContext n}
    {extended : SemanticContext (n + 1)} {capture : Environment n slots}
    {extraType : Value n} {extraValue : Value (n + 1)}
    (captured : StableCapture source ambient capture)
    (types : extended.types = ambient.types.weaken.extend extraType.weaken)
    (values : extended.values = ambient.values.weaken.extend extraValue) :
    StableCapture source extended capture.weaken := by
  refine ⟨?_, ?_⟩
  · simpa only [Environment.weaken, Environment.rename_id] using
      captured.original.reindex id Fin.succ (Environment.lookup_rename capture Fin.succ)
  · intro _ s t env env' sub
    cases s <;> cases t <;> cases env <;> cases env'
    obtain ⟨_, _, left, right, instantiated⟩ := captured.replay (sub.beforeExtension types values)
    exact ⟨_, _, left.underExtension _, right.underExtension _, instantiated⟩

/-- Compute a source type in the captured slots. Factoring replay gives an
    interpretation at the exact computed type in the ambient context. -/
theorem StableCapture.interpretType {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} {type : Value slots}
    (captured : StableCapture source ambient capture) (stable : StableType source type)
    (computed : Value.Reevaluates capture type A) : StableType ambient A := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, relation, level, leftType, rightType, model⟩ := stable instantiated
  exact ⟨_, _, relation, level, computed.factor leftType leftEnv,
    computed.factor rightType rightEnv, model⟩

theorem StableCapture.operand {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} {type value : Value slots}
    (captured : StableCapture source ambient capture) (stable : StableOperand source type value)
    (typeComputed : Value.Reevaluates capture type A) (valueComputed : Value.Reevaluates capture value a) :
    StableOperand ambient A a := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, leftValue, rightValue, _, _, relation, level, leftType, rightType, model, member⟩ :=
    stable instantiated
  exact ⟨_, _, valueComputed.factor leftValue leftEnv, valueComputed.factor rightValue rightEnv,
    _, _, relation, level, typeComputed.factor leftType leftEnv,
    typeComputed.factor rightType rightEnv, model, member⟩

/-- Looking up a lexical slot identifies the saved argument and interprets
    it at the type obtained by replaying that slot's declaration. -/
theorem StableCapture.lookup {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} (captured : StableCapture source ambient capture) (slot : Fin slots)
    (typeComputed : Value.Reevaluates capture (source.types.lookup slot) A) :
    StableOperand ambient A (capture.lookup slot) := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, relation, level, leftType, rightType, model, member⟩ := instantiated.lookup slot
  exact ⟨_, _, leftEnv.lookup slot, rightEnv.lookup slot, _, _, relation, level,
    typeComputed.factor leftType leftEnv, typeComputed.factor rightType rightEnv, model, member⟩

/-- A conversion justified in a closure's typing context transports to
    the exact replayed types in the context that supplies its arguments. -/
theorem StableCapture.compareTypes {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} {type other : Value slots}
    (captured : StableCapture source ambient capture)
    (stable : StableType source type) (stableOther : StableType source other)
    (agrees : DiagonalTypeComparison source source type other)
    (first : Value.Reevaluates capture type A) (second : Value.Reevaluates capture other B) :
    DiagonalTypeComparison ambient ambient A B := by
  intro _ _ _ _ _ _ sub _ left right
  obtain ⟨_, _, firstEnv, secondEnv, instantiated⟩ := captured.replay sub
  cases firstEnv.deterministic secondEnv
  obtain ⟨_, _, _, _, typeLeft, _, _⟩ := stable instantiated
  obtain ⟨_, _, _, _, typeRight, _, _⟩ := stableOther instantiated
  cases (first.factor typeLeft firstEnv).deterministic left
  cases (second.factor typeRight firstEnv).deterministic right
  exact agrees instantiated instantiated typeLeft typeRight

private theorem StableCapture.evaluation {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} {term : Term slots} {type : Value slots}
    (captured : StableCapture source ambient capture)
    (related : ∀ {m} {left right : Environment m slots},
      RelatedSubstitution .standard source left right left right →
      RelatedEvaluation .standard left right left right term type)
    (typeComputed : Value.Reevaluates capture type A) (evaluated : Evaluates capture term a) :
    StableOperand ambient A a := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, leftRun, rightRun, _, _, relation, level, leftType, rightType, model, member⟩ :=
    related instantiated
  exact ⟨_, _, evaluated.reevaluates leftRun leftEnv, evaluated.reevaluates rightRun rightEnv,
    _, _, relation, level, typeComputed.factor leftType leftEnv,
    typeComputed.factor rightType rightEnv, model, member⟩

theorem StableCapture.checked {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots}
    (captured : StableCapture source ambient capture)
    (typing : Checks source expression type term) (comparisons : LocalComparisons (.check typing))
    (stable : StableType source type) (typeComputed : Value.Reevaluates capture type A)
    (evaluated : Evaluates capture term a) :
    StableOperand ambient A a :=
  captured.evaluation (fun sub => typing.relatedEvaluation comparisons sub (stable sub)) typeComputed evaluated

theorem StableCapture.synthesized {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots}
    (captured : StableCapture source ambient capture)
    (typing : Synthesizes source expression term type) (comparisons : LocalComparisons (.synth typing))
    (typeComputed : Value.Reevaluates capture type A) (evaluated : Evaluates capture term a) :
    StableOperand ambient A a :=
  captured.evaluation (fun sub => typing.relatedEvaluation comparisons sub) typeComputed evaluated

theorem StableCapture.formed {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots}
    (captured : StableCapture source ambient capture)
    (formation : FormsType source expression term type level)
    (comparisons : LocalComparisons (.formation formation)) (evaluated : Evaluates capture term A) :
    StableType ambient A := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, relation, leftRun, rightRun, model⟩ := formation.relatedFormation comparisons instantiated
  exact ⟨_, _, relation, level, evaluated.reevaluates leftRun leftEnv,
    evaluated.reevaluates rightRun rightEnv, model⟩

private theorem RelatedSubstitution.bindCaptured {source : SemanticContext slots} {type : Value slots}
    {s t : Environment m n} {capture : Environment n slots} {left right : Environment m slots}
    (instantiated : RelatedSubstitution .standard source left right left right)
    (leftEnv : Environment.Reevaluates s capture left) (rightEnv : Environment.Reevaluates t capture right)
    (computed : Value.Reevaluates capture type A)
    (stable : StableType source type) (argument : RelatedValueAt .standard s t A a b) :
    RelatedSubstitution .standard (source.bind type) (left.extend a) (right.extend b)
      (left.extend a) (right.extend b) := by
  obtain ⟨_, _, relation, level, leftType, rightType, model⟩ := stable instantiated
  have member := argument.member (computed.factor leftType leftEnv) (computed.factor rightType rightEnv) model
  exact instantiated.bind ⟨_, _, relation, level, leftType, rightType, model, member⟩

/-- A typed argument fills the next lexical slot of a capture. -/
theorem StableCapture.bind {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots} {type : Value slots}
    (captured : StableCapture source ambient capture)
    (typeStable : StableType source type) (typeComputed : Value.Reevaluates capture type A)
    (argument : StableOperand ambient A a) :
    StableCapture (source.bind type) ambient (capture.extend a) := by
  refine ⟨.extend (captured.original.underExtension a) (.neutral (.var 0)), ?_⟩
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, leftArg, rightArg, member⟩ := argument sub
  exact ⟨_, _, .extend leftEnv leftArg, .extend rightEnv rightArg,
    instantiated.bindCaptured leftEnv rightEnv typeComputed typeStable member⟩

/-- A transparent definition evaluates in the already captured slots.
    The definition in the source context is replayed to the same value. -/
theorem StableCapture.defineChecked {source : SemanticContext slots} {ambient : SemanticContext n}
    {capture : Environment n slots}
    (captured : StableCapture source ambient capture)
    (typing : Checks source expression type term) (comparisons : LocalComparisons (.check typing))
    (stable : StableType source type) (definition : Evaluates source.values term value)
    (evaluated : Evaluates capture term a) :
    StableCapture (source.define type value) ambient (capture.extend a) := by
  have valueReplay := definition.reevaluates evaluated captured.original
  refine ⟨.extend (captured.original.underExtension a) (valueReplay.underExtension a), ?_⟩
  intro _ _ _ _ _ sub
  obtain ⟨_, _, leftEnv, rightEnv, instantiated⟩ := captured.replay sub
  obtain ⟨_, _, left, right, member⟩ := typing.relatedEvaluation comparisons instantiated (stable instantiated)
  exact ⟨_, _, .extend leftEnv (evaluated.reevaluates left leftEnv),
    .extend rightEnv (evaluated.reevaluates right rightEnv),
    instantiated.define member (definition.reevaluates left instantiated.leftReevaluation)
      (definition.reevaluates right instantiated.rightReevaluation)⟩

end Tartlet.Proofs
