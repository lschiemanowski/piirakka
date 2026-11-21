import Tartlet.Proofs.SyntacticContexts

/-!
# Exact formation in captured telescopes

Every validity witness can be presented as a type formation in a
syntactic telescope and its evaluation in typed captured slots.
For Π, Σ, and equality introductions this exposes the original
components before evaluation changes any lexical environment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def InstantiatedFormation (context : SemanticContext n) {slots : Nat} (term : Term slots)
    (value : Value n) (level : Nat) : Prop :=
  ∃ (telescope : Context slots) (lexical : SemanticContext slots) (env : Environment n slots)
    (expression : Expr slots) (lexicalType : Value slots),
    Context.WellFormed telescope lexical ∧ Instantiates context telescope env ∧
    FormsType lexical expression term lexicalType level ∧ Evaluates env term value

theorem _root_.Tartlet.Semantics.Instantiates.renameAmbient {source : SemanticContext n} {target : SemanticContext m}
    {env : Environment n slots} (captured : Instantiates source telescope env) (ρ : Renaming n m)
    (move : ∀ {A a}, Denotes source A a → Denotes target (A.rename ρ) (a.rename ρ)) :
    Instantiates target telescope (env.rename ρ) :=
  match captured with
  | .empty => .empty
  | .bind prior domain argument => .bind (prior.renameAmbient ρ move) (domain.rename ρ) (move argument)
  | .define prior evaluated => .define (prior.renameAmbient ρ move) (evaluated.rename ρ)
termination_by structural captured

theorem InstantiatedFormation.renameAmbient {source : SemanticContext n} {target : SemanticContext m}
    {A : Value n} (formed : InstantiatedFormation source term A level) (ρ : Renaming n m)
    (move : ∀ {B b}, Denotes source B b → Denotes target (B.rename ρ) (b.rename ρ)) :
    InstantiatedFormation target term (A.rename ρ) level := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  exact ⟨_, _, _, _, _, wellFormed, Instantiates.renameAmbient captured ρ move, formation, evaluated.rename ρ⟩

theorem InstantiatedFormation.valid {context : SemanticContext n} {A : Value n}
    (formed : InstantiatedFormation context term A level) : ValidType context A := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, typed, evaluated⟩ := formed
  exact .instantiated wellFormed captured typed evaluated

theorem _root_.Tartlet.Semantics.FormsType.instantiatedOrigin {context : SemanticContext n}
    (formed : FormsType context expression term type level) (wellFormed : context.WellFormed) :
    InstantiatedFormation context term type level := by
  obtain ⟨_, _, _, lexical, captured, _, typed⟩ := formed.inSyntacticContext wellFormed
  exact ⟨_, _, _, _, _, lexical, captured, typed, formed.evaluates⟩

theorem _root_.Tartlet.Semantics.ValidType.instantiatedOrigin {context : SemanticContext n} {A : Value n}
    (valid : ValidType context A) (wellFormed : context.WellFormed) :
    ∃ (slots : Nat) (term : Term slots) (level : Nat), InstantiatedFormation context term A level :=
  match n, context, A, valid with
  | _, _, _, .formed formed => ⟨_, _, _, formed.instantiatedOrigin wellFormed⟩
  | _, _, _, .instantiated lexical captured formed evaluated =>
    ⟨_, _, _, _, _, _, _, _, lexical, captured, formed, evaluated⟩
  | _, _, _, .weakenBind declared prior => by
    obtain ⟨_, _, _, origin⟩ := prior.instantiatedOrigin (wellFormed.beforeExtension rfl rfl)
    exact ⟨_, _, _, origin.renameAmbient Fin.succ (.weakenBind declared ·)⟩
  | _, _, _, .weakenDefine declared definition prior => by
    obtain ⟨_, _, _, origin⟩ := prior.instantiatedOrigin (wellFormed.beforeExtension rfl rfl)
    exact ⟨_, _, _, origin.renameAmbient Fin.succ (.weakenDefine declared definition ·)⟩
termination_by structural valid

/-- Replaying the lexical values through a typed instantiation returns
    exactly its stored slots, including transparent definitions. -/
theorem _root_.Tartlet.Semantics.Instantiates.realizesValues {target : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots}
    (captured : Instantiates target telescope env) (wellFormed : Context.WellFormed telescope lexical) :
    Environment.Reevaluates env lexical.values env :=
  match captured, wellFormed with
  | .empty, .empty => .empty
  | .bind prior _ _, .bind before _ =>
    .extend ((prior.realizesValues before).underExtension _) (.neutral (.var 0))
  | .define prior evaluated, .define before _ _ original =>
    let replay := prior.realizesValues before
    .extend (replay.underExtension _) ((original.reevaluates evaluated replay).underExtension _)
termination_by structural captured

theorem _root_.Tartlet.Semantics.FormsType.evaluatesInInstantiation {target : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots}
    (formed : FormsType lexical expression term type level) (wellFormed : Context.WellFormed telescope lexical)
    (captured : Instantiates target telescope env) (ambient : target.WellFormed) :
    ∃ value, Evaluates env term value := by
  obtain ⟨_, contexts, tracked⟩ := ambient.represented
  obtain ⟨represented, layout, saved, _⟩ := captured.represented wellFormed contexts tracked
  have verified := (TypingDerivation.formation formed).verified wellFormed.tracked
  have assigned := saved.capture.atIdentity tracked.computed saved.replay
  obtain ⟨_, _, _, run, _, _⟩ := formed.relatedFormation verified.comparisons assigned
  have raw : ReindexedSlots represented env id id := by
    intro slot
    simpa only [Environment.rename_id] using (layout slot).symm
  obtain ⟨_, evaluated, _⟩ := run.reindexLexical raw term.rename_id.symm
  exact ⟨_, by simpa only [Syntax.rename_id] using evaluated⟩

inductive ReplayedSlot (target : SemanticContext n) (type value : Value n) : Prop where
  | argument (valid : ValidType target type) (denotes : Denotes target type value) :
      ReplayedSlot target type value
  | definition {lexical : SemanticContext slots} {env : Environment n slots}
      (wellFormed : Context.WellFormed telescope lexical) (captured : Instantiates target telescope env)
      (formed : FormsType lexical typeExpr typeTerm lexicalType level)
      (checked : Checks lexical expression lexicalType term)
      (typeRun : Evaluates env typeTerm type) (run : Evaluates env term value) :
      ReplayedSlot target type value

theorem ReplayedSlot.validity {target : SemanticContext n} {type value : Value n}
    (slot : ReplayedSlot target type value) : ValidType target type ∧ Denotes target type value := by
  cases slot with
  | argument valid denotes => exact ⟨valid, denotes⟩
  | definition lexical captured formed checked typeRun run =>
    exact ⟨.instantiated lexical captured formed typeRun,
      .instantiated lexical captured formed checked typeRun run⟩

/-- A replayed slot keeps the exact type of its declaration. For a
    transparent definition it also keeps the separate body derivation. -/
theorem _root_.Tartlet.Semantics.Instantiates.replayedSlot {target : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots}
    (captured : Instantiates target telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : target.WellFormed) :
    ∀ (slot : Fin slots), Value.Reevaluates env (lexical.types.lookup slot) A →
      ReplayedSlot target A (env.lookup slot) :=
  match captured, wellFormed with
  | .empty, .empty => fun slot => Fin.elim0 slot
  | .bind prior typeEval argument, .bind before formed => fun slot replayed =>
    Fin.cases (fun replayed => by
      have run := formed.evaluates.reevaluates typeEval (prior.realizesValues before)
      cases replayed.deterministic (run.underExtension _)
      exact .argument (.instantiated before prior formed typeEval) argument)
      (fun earlier replayed => by
        apply prior.replayedSlot before ambient earlier
        simp only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
          Environment.lookup_rename] at replayed
        exact Value.Reevaluates.pullback _ Fin.succ (fun _ => rfl) replayed) slot replayed
  | .define prior evaluated, .define before formed checked _ => fun slot replayed =>
    Fin.cases (fun replayed => by
      obtain ⟨_, typeEval⟩ := formed.evaluatesInInstantiation before prior ambient
      have run := formed.evaluates.reevaluates typeEval (prior.realizesValues before)
      cases replayed.deterministic (run.underExtension _)
      exact .definition before prior formed checked typeEval evaluated)
      (fun earlier replayed => by
        apply prior.replayedSlot before ambient earlier
        simp only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
          Environment.lookup_rename] at replayed
        exact Value.Reevaluates.pullback _ Fin.succ (fun _ => rfl) replayed) slot replayed
termination_by structural captured

theorem InstantiatedFormation.annotationBody {context : SemanticContext n} {A : Value n}
    (formed : InstantiatedFormation context (.the annotation body) A level) :
    InstantiatedFormation context body A level := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  cases formation with
  | type synthesized lexicalEval =>
    cases synthesized with
    | ann _ checked =>
      cases checked with
      | conv typed agrees =>
        cases (RigidType.universe level).eq_of_agrees agrees.symm
        cases evaluated with
        | the _ run =>
          cases lexicalEval with
          | the _ lexicalRun =>
            exact ⟨_, _, _, _, _, wellFormed, captured, .type typed lexicalRun, run⟩

theorem InstantiatedFormation.pi {context : SemanticContext n} {A : Value n}
    (formed : InstantiatedFormation context (.pi domain body) (.pi A C) level) :
    ValidType context A ∧
      ∀ {a B}, Denotes context A a → AppliesClosure C a B → ValidType context B := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  cases formation with
  | type synthesized _ =>
    cases synthesized with
    | pi domainForms bodyForms =>
      cases evaluated with
      | pi _ domainEval =>
        exact ⟨.instantiated wellFormed captured domainForms domainEval,
          fun argument applied => validInstantiatedFiber wellFormed domainForms.rechecksElaboration bodyForms
            captured domainEval argument applied⟩

theorem InstantiatedFormation.sigma {context : SemanticContext n} {A : Value n}
    (formed : InstantiatedFormation context (.sigma domain body) (.sigma A C) level) :
    ValidType context A ∧
      ∀ {a B}, Denotes context A a → AppliesClosure C a B → ValidType context B := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  cases formation with
  | type synthesized _ =>
    cases synthesized with
    | sigma domainForms bodyForms =>
      cases evaluated with
      | sigma _ domainEval =>
        exact ⟨.instantiated wellFormed captured domainForms domainEval,
          fun argument applied => validInstantiatedFiber wellFormed domainForms.rechecksElaboration bodyForms
            captured domainEval argument applied⟩

theorem InstantiatedFormation.equality {context : SemanticContext n} {A a b : Value n}
    (formed : InstantiatedFormation context (.eq carrier first last) (.eq A a b) level) :
    ValidType context A ∧ Denotes context A a ∧ Denotes context A b := by
  obtain ⟨_, _, _, _, _, wellFormed, captured, formation, evaluated⟩ := formed
  cases formation with
  | type synthesized _ =>
    cases synthesized with
    | eq carrierForms firstChecks lastChecks =>
      cases evaluated with
      | eq carrierEval firstEval lastEval =>
        exact ⟨.instantiated wellFormed captured carrierForms carrierEval,
          .instantiated wellFormed captured carrierForms firstChecks carrierEval firstEval,
          .instantiated wellFormed captured carrierForms lastChecks carrierEval lastEval⟩

theorem _root_.Tartlet.Semantics.FormsType.piValidity {context : SemanticContext n} {A : Value n}
    (formed : FormsType context expression (.pi domain body) (.pi A C) level) (wellFormed : context.WellFormed) :
    ValidType context A ∧
      ∀ {a B}, Denotes context A a → AppliesClosure C a B → ValidType context B :=
  (formed.instantiatedOrigin wellFormed).pi

theorem _root_.Tartlet.Semantics.FormsType.sigmaValidity {context : SemanticContext n} {A : Value n}
    (formed : FormsType context expression (.sigma domain body) (.sigma A C) level)
    (wellFormed : context.WellFormed) :
    ValidType context A ∧
      ∀ {a B}, Denotes context A a → AppliesClosure C a B → ValidType context B :=
  (formed.instantiatedOrigin wellFormed).sigma

theorem _root_.Tartlet.Semantics.FormsType.equalityValidity {context : SemanticContext n} {A a b : Value n}
    (formed : FormsType context expression (.eq carrier first last) (.eq A a b) level)
    (wellFormed : context.WellFormed) : ValidType context A ∧ Denotes context A a ∧ Denotes context A b :=
  (formed.instantiatedOrigin wellFormed).equality

end Tartlet.Proofs
