import Tartlet.Proofs.VerifiedSessions
import Tartlet.Proofs.WeakeningChecking

/-!
# Tracking an instantiated telescope

The lexical typing derivations provide comparisons. Each argument
supplies its value at the instantiated type. Definitions evaluate in
the already tracked prefix.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

structure TrackedInstantiation (source : SemanticContext slots) (target : SemanticContext n)
    (env : Environment n slots) : Prop where
  capture : StableCapture source target env
  replay : Environment.Reevaluates target.values env env
  origins : OriginEnvironment (RuntimeOrigin target) source env

theorem TrackedInstantiation.trackFormation {source : SemanticContext slots} {target : SemanticContext n}
    {env : Environment n slots} (saved : TrackedInstantiation source target env)
    (computed : ContextComputation target) (formation : FormsType source expression term type level)
    (verified : LocalComparisons (.formation formation)) (evaluated : Evaluates env term revised) :
    TrackedOperand target (.universe level) revised :=
  (SynthesizedInCapture.fromFormation saved.capture saved.replay saved.origins formation verified evaluated).trackEvaluation
    computed

theorem TrackedInstantiation.trackChecked {source : SemanticContext slots} {target : SemanticContext n}
    {env : Environment n slots} (saved : TrackedInstantiation source target env)
    (computed : ContextComputation target) (formation : FormsType source typeExpr typeTerm type level)
    (typeKnown : LocalComparisons (.formation formation)) (typeEval : Evaluates env typeTerm expected)
    (checked : Checks source expression type term) (known : LocalComparisons (.check checked))
    (evaluated : Evaluates env term value) : TrackedOperand target expected value := by
  have typeReplay := formation.evaluates.reevaluates typeEval saved.capture.original
  exact (CheckedInCapture.checked saved.capture saved.replay saved.origins checked known
    (formation.stableTypeOfComparisons typeKnown) typeReplay evaluated).trackEvaluation computed

theorem TrackedInstantiation.extendBinding {source : SemanticContext slots} {target : SemanticContext n}
    {env : Environment n slots} {A a : Value n}
    (saved : TrackedInstantiation source target env) (sourceTracked : TrackedContext source)
    (targetTracked : TrackedContext target) (formation : FormsType source expression term type level)
    (domainEval : Evaluates env term A)
    (argument : TrackedType target A → TrackedOperand target A a) :
    TrackedInstantiation (source.bind type) target (env.extend a) := by
  have verified := (TypingDerivation.formation formation).verified sourceTracked
  have code := saved.trackFormation targetTracked.computed formation verified.comparisons domainEval
  have supplied := argument code.asType
  have typeReplay := formation.evaluates.reevaluates domainEval saved.capture.original
  exact ⟨saved.capture.bind (formation.stableTypeOfComparisons verified.comparisons) typeReplay supplied.stable,
    .extend saved.replay supplied.valueReplay, OriginEnvironment.bind saved.origins typeReplay supplied.origin⟩

theorem TrackedInstantiation.extendDefinition {source : SemanticContext slots} {target : SemanticContext n}
    {env : Environment n slots}
    (saved : TrackedInstantiation source target env) (sourceTracked : TrackedContext source)
    (targetTracked : TrackedContext target) (formation : FormsType source typeExpr typeTerm type level)
    (checked : Checks source expression type term)
    (original : Evaluates source.values term originalValue) (evaluated : Evaluates env term value) :
    TrackedInstantiation (source.define type originalValue) target (env.extend value) := by
  have verified := (TypingDerivation.formation formation).verified sourceTracked
  have stable : StableType source type := formation.stableTypeOfComparisons verified.comparisons
  have supported := formation.evaluates.supported sourceTracked.valueSupport
  have body := (TypingDerivation.check checked).verified ⟨sourceTracked, verified.output.asType, supported⟩
  have lexical := saved.capture.atIdentity targetTracked.computed saved.replay
  obtain ⟨_, _, _, typeEval, _, _⟩ := formation.relatedFormation verified.comparisons lexical
  have replay := formation.evaluates.reevaluates typeEval saved.capture.original
  have operand := saved.trackChecked targetTracked.computed formation verified.comparisons typeEval
    checked body.comparisons evaluated
  exact ⟨saved.capture.defineChecked checked body.comparisons stable original evaluated,
    .extend saved.replay operand.valueReplay, OriginEnvironment.define saved.origins replay operand.origin⟩

/-- Tracking arguments at the instantiated declarations is enough to
    recover the exact runtime origins of every lexical slot. -/
theorem _root_.Tartlet.Semantics.Instantiates.tracked {target : SemanticContext n}
    {source : SemanticContext slots} {env : Environment n slots}
    (instantiated : Instantiates target telescope env) (wellFormed : Context.WellFormed telescope source)
    (targetTracked : TrackedContext target)
    (trackArgument : ∀ {A a}, Denotes target A a → TrackedType target A → TrackedOperand target A a) :
    TrackedInstantiation source target env :=
  match instantiated, wellFormed with
  | .empty, .empty => ⟨.empty, .empty, OriginEnvironment.empty⟩
  | .bind prior domainEval argument, .bind priorWellFormed formation =>
    (prior.tracked priorWellFormed targetTracked trackArgument).extendBinding priorWellFormed.tracked
      targetTracked formation domainEval (trackArgument argument)
  | .define prior evaluated, .define priorWellFormed formation checked original =>
    (prior.tracked priorWellFormed targetTracked trackArgument).extendDefinition priorWellFormed.tracked
      targetTracked formation checked original evaluated
termination_by structural instantiated

private def TracksSmallerContexts (limit : Nat) : Prop :=
  ∀ {n} {context : SemanticContext n}, n < limit → context.WellFormed → TrackedContext context

/-- The lambda's original lexical body stays fixed when the evaluated
    closure is moved into a longer ambient context. -/
def TracksWeakenedLambdasThrough (limit : Nat) : Prop :=
  ∀ {n m} {source : SemanticContext n} {target : SemanticContext m} {rename : Renaming n m}
    {D : Value n} {C : Closure n} {expression : Expr (n + 1)} {body : Term (n + 1)} {B : Value (n + 1)},
    m ≤ limit → TrackedExtension source target rename → n < m →
    AppliesClosure C.weaken D.freshNeutral B → Checks (source.bind D) expression B body →
    TrackedType target ((Value.pi D C).rename rename) → ((Value.pi D C).rename rename).Supported target.Reflected →
    TrackedOperand target ((Value.pi D C).rename rename) (.lam (.syntax (source.values.rename rename) body))

mutual
  private theorem _root_.Tartlet.Semantics.Denotes.trackAlong {source : SemanticContext n} {A a : Value n}
      {target : SemanticContext m} {rename : Renaming n m} (denotes : Denotes source A a)
      (extension : TrackedExtension source target rename) (wellFormed : target.WellFormed)
      (scope : m ≤ limit) (prior : TracksSmallerContexts limit) (lambdas : TracksWeakenedLambdasThrough limit)
      (expected : TrackedType target (A.rename rename)) (support : (A.rename rename).Supported target.Reflected) :
      TrackedOperand target (A.rename rename) (a.rename rename) :=
    match n, source, A, a, denotes with
    | _, _, _, _, .checked typing evaluated =>
      typing.weakenedOperand evaluated extension expected support (lambdas scope extension)
    | _, _, _, _, .synthesized typing evaluated =>
      let tracked := extension.sourceTracked
      let verified := (TypingDerivation.synth typing).verified tracked
      extension.tracksOperand (tracked.trackSynthesis typing verified.comparisons evaluated)
    | _, _, _, _, .instantiated lexicalWF instantiated formation checked typeEval evaluated =>
      let lexical := lexicalWF.tracked
      let code := (TypingDerivation.formation formation).verified lexical
      let verified := (TypingDerivation.check checked).verified
        ⟨lexical, code.output.asType, formation.evaluates.supported lexical.valueSupport⟩
      let tracked := extension.sourceTracked
      let saved := instantiated.trackArguments lexicalWF (extension.sourceWellFormed wellFormed)
        (Nat.le_trans extension.scope_le scope) prior lambdas tracked
      extension.tracksOperand
        (saved.trackChecked tracked.computed formation code.comparisons typeEval checked verified.comparisons evaluated)
    | _, _, _, _, .weakenBind _ original | _, _, _, _, .weakenDefine _ _ original => by
      have extendedWF := extension.sourceWellFormed wellFormed
      have earlierWF := extendedWF.beforeExtension rfl rfl
      have earlier := prior (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans extension.scope_le scope)) earlierWF
      have step : TrackedExtension _ _ Fin.succ := .extend (.refl earlier) rfl rfl extension.sourceTracked
      have moved := step.compose extension
      have tracked := original.trackAlong moved wellFormed scope prior lambdas
        (by simpa only [Value.weaken, Value.rename_comp] using expected)
        (by simpa only [Value.weaken, Value.rename_comp] using support)
      simpa only [Value.weaken, Value.rename_comp] using tracked
  termination_by structural denotes

  private theorem _root_.Tartlet.Semantics.Instantiates.trackArguments {target : SemanticContext n}
      {source : SemanticContext slots} {env : Environment n slots}
      (instantiated : Instantiates target telescope env) (lexicalWF : Context.WellFormed telescope source)
      (wellFormed : target.WellFormed) (scope : n ≤ limit)
      (prior : TracksSmallerContexts limit) (lambdas : TracksWeakenedLambdasThrough limit)
      (tracked : TrackedContext target) : TrackedInstantiation source target env :=
    match instantiated, lexicalWF with
    | .empty, .empty => ⟨.empty, .empty, OriginEnvironment.empty⟩
    | .bind previous domainEval argument, .bind priorWellFormed formation =>
      (previous.trackArguments priorWellFormed wellFormed scope prior lambdas tracked).extendBinding
        priorWellFormed.tracked tracked formation domainEval (fun expected => by
          have support := domainEval.supported (previous.supported tracked.valueSupport)
          simpa only [Value.rename_id] using argument.trackAlong (.refl tracked) wellFormed scope prior lambdas
            (by simpa only [Value.rename_id] using expected) (by simpa only [Value.rename_id] using support))
    | .define previous evaluated, .define priorWellFormed formation checked original =>
      (previous.trackArguments priorWellFormed wellFormed scope prior lambdas tracked).extendDefinition priorWellFormed.tracked
        tracked formation checked original evaluated
  termination_by structural instantiated
end

private theorem _root_.Tartlet.Semantics.ValidType.trackAt {target : SemanticContext n} {A : Value n}
    (valid : ValidType target A) (wellFormed : target.WellFormed) (tracked : TrackedContext target)
    (scope : n ≤ limit) (prior : TracksSmallerContexts limit) (lambdas : TracksWeakenedLambdasThrough limit) :
    TrackedType target A :=
  match n, target, A, valid with
  | _, _, _, .formed formation => ((TypingDerivation.formation formation).verified tracked).output.asType
  | _, _, _, .instantiated lexicalWF instantiated formation evaluated =>
    let known := ((TypingDerivation.formation formation).verified lexicalWF.tracked).comparisons
    let saved := instantiated.trackArguments lexicalWF wellFormed scope prior lambdas tracked
    (saved.trackFormation tracked.computed formation known evaluated).asType
  | _, _, _, .weakenBind _ original | _, _, _, .weakenDefine _ _ original => by
    have earlierWF := wellFormed.beforeExtension rfl rfl
    have smaller := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) scope
    have earlier := prior smaller earlierWF
    have result := original.trackAt earlierWF earlier (Nat.le_of_lt smaller) prior lambdas
    exact result.weakenAcross earlier.computed rfl rfl
termination_by structural valid

theorem _root_.Tartlet.Semantics.ValidType.trackedClosed {A : Value 0}
    (valid : ValidType SemanticContext.empty A) : TrackedType SemanticContext.empty A :=
  valid.trackAt .empty TrackedContext.empty (Nat.le_refl 0)
    (by intro _ _ lt; exact (Nat.not_lt_zero _ lt).elim)
    (by intro _ _ _ _ _ _ _ _ _ _ bounded _ smaller; omega)

private theorem TracksWeakenedLambdasThrough.restrict
    (lambdas : TracksWeakenedLambdasThrough n) (bound : m ≤ n) : TracksWeakenedLambdasThrough m := by
  intro _ _ _ _ _ _ _ _ _ _ scope
  exact lambdas (Nat.le_trans scope bound)

/-- All context cases reduce to tracking an evaluated lambda when
    its original checking derivation belongs to a shorter prefix. -/
theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.trackWithWeakenedLambdas
    {context : SemanticContext n} (wellFormed : context.WellFormed)
    (lambdas : TracksWeakenedLambdasThrough n) : TrackedContext context := by
  induction n using Nat.strongRecOn with
  | ind n recurse =>
    have prior : TracksSmallerContexts n := fun {_} {_} smaller earlier =>
      recurse _ smaller earlier (lambdas.restrict (Nat.le_of_lt smaller))
    cases wellFormed with
    | empty => exact TrackedContext.empty
    | bind earlier valid =>
      have tracked := prior (Nat.lt_succ_self _) earlier
      exact tracked.bind (valid.trackAt earlier tracked (Nat.le_succ _) prior lambdas)
        (valid.supported tracked.valueSupport)
    | defineChecked earlier formed typed evaluated =>
      have tracked := prior (Nat.lt_succ_self _) earlier
      have formation := (TypingDerivation.formation formed).verified tracked
      have expected := formation.output.asType
      have support := formed.evaluates.supported tracked.valueSupport
      have checked := (TypingDerivation.check typed).verified ⟨tracked, expected, support⟩
      exact tracked.define expected (tracked.trackCheck typed checked.comparisons expected evaluated)
        support (evaluated.supported tracked.valueSupport)
    | define earlier typed evaluated =>
      have tracked := prior (Nat.lt_succ_self _) earlier
      have verified := (TypingDerivation.synth typed).verified tracked
      exact tracked.define verified.output (tracked.trackSynthesis typed verified.comparisons evaluated)
        (typed.supportedType tracked.typeSupport tracked.valueSupport) (evaluated.supported tracked.valueSupport)

theorem _root_.Tartlet.Semantics.ValidType.trackWithWeakenedLambdas
    {context : SemanticContext n} (valid : ValidType context A) (wellFormed : context.WellFormed)
    (lambdas : TracksWeakenedLambdasThrough n) : TrackedType context A :=
  valid.trackAt wellFormed (wellFormed.trackWithWeakenedLambdas lambdas) (Nat.le_refl _)
    (fun {_} {_} smaller earlier => earlier.trackWithWeakenedLambdas (lambdas.restrict (Nat.le_of_lt smaller)))
    lambdas

theorem _root_.Tartlet.Semantics.Denotes.trackWithWeakenedLambdas
    {context : SemanticContext n} {A a : Value n} (denotes : Denotes context A a)
    (wellFormed : context.WellFormed) (expected : TrackedType context A)
    (support : A.Supported context.Reflected) (lambdas : TracksWeakenedLambdasThrough n) :
    TrackedOperand context A a := by
  have tracked := wellFormed.trackWithWeakenedLambdas lambdas
  simpa only [Value.rename_id] using denotes.trackAlong (.refl tracked) wellFormed (Nat.le_refl _)
    (fun {_} {_} smaller earlier => earlier.trackWithWeakenedLambdas (lambdas.restrict (Nat.le_of_lt smaller)))
    lambdas (by simpa only [Value.rename_id] using expected) (by simpa only [Value.rename_id] using support)

theorem _root_.Tartlet.Semantics.Instantiates.trackWithWeakenedLambdas
    {context : SemanticContext n} {source : SemanticContext slots} {env : Environment n slots}
    (captured : Instantiates context telescope env) (lexical : Context.WellFormed telescope source)
    (wellFormed : context.WellFormed) (lambdas : TracksWeakenedLambdasThrough n) :
    TrackedInstantiation source context env :=
  captured.trackArguments lexical wellFormed (Nat.le_refl _)
    (fun {_} {_} smaller earlier => earlier.trackWithWeakenedLambdas (lambdas.restrict (Nat.le_of_lt smaller)))
    lambdas (wellFormed.trackWithWeakenedLambdas lambdas)

/-- Context tracking reduces to the validity witness for a supplied
    binder type. Definitions already carry the derivations needed to
    track their declared types and stored values. -/
theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.tracked_of_validTypes
    {context : SemanticContext n} (wellFormed : context.WellFormed)
    (trackType : ∀ {m} {prior : SemanticContext m} {A : Value m},
      prior.WellFormed → TrackedContext prior → ValidType prior A → TrackedType prior A) :
    TrackedContext context := by
  induction wellFormed with
  | empty => exact TrackedContext.empty
  | bind prior valid tracked =>
    exact tracked.bind (trackType prior tracked valid) (valid.supported tracked.valueSupport)
  | defineChecked _ formed typed evaluated tracked =>
    have formation := (TypingDerivation.formation formed).verified tracked
    have expected := formation.output.asType
    have support := formed.evaluates.supported tracked.valueSupport
    have checked := (TypingDerivation.check typed).verified ⟨tracked, expected, support⟩
    exact tracked.define expected (tracked.trackCheck typed checked.comparisons expected evaluated)
      support (evaluated.supported tracked.valueSupport)
  | define _ typed evaluated tracked =>
    have verified := (TypingDerivation.synth typed).verified tracked
    exact tracked.define verified.output (tracked.trackSynthesis typed verified.comparisons evaluated)
      (typed.supportedType tracked.typeSupport tracked.valueSupport) (evaluated.supported tracked.valueSupport)

end Tartlet.Proofs
