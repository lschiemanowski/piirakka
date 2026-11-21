import Tartlet.Proofs.Support
import Tartlet.Proofs.RelatedSubstitution
import Tartlet.Semantics.ContextWellFormed

/-!
# Reflected slots of a context

Bindings stand for ambient variables. Definitions stand for computed
values, whose ambient references come from earlier bindings. This makes
the replayed lexical environment itself an assignment for the same
context: at a reflected slot it contains exactly the assigned value.
-/

namespace Tartlet.Semantics

/-- The value in this slot is the neutral reflected for the slot itself. -/
def SemanticContext.Reflected (context : SemanticContext n) (slot : Fin n) : Prop :=
  ∃ type, context.values.lookup slot = .neutral type (.var slot)

theorem SemanticContext.Reflected.extendScope {context : SemanticContext n}
    {extended : SemanticContext (n + 1)} {value : Value (n + 1)}
    (values : extended.values = context.values.weaken.extend value)
    (reflected : context.Reflected slot) : extended.Reflected slot.succ := by
  obtain ⟨type, reflected⟩ := reflected
  refine ⟨type.weaken, ?_⟩
  simp only [values, Environment.lookup, Fin.cases_succ, Environment.weaken,
    Environment.lookup_rename, reflected, Value.rename, Neutral.rename, Value.weaken]

private theorem Environment.Supported.weakenedPrefix {env : Environment n slots}
    {value : Value (n + 1)} {ρ : Renaming (n + 1) m}
    (support : ((env.weaken.extend value).rename ρ).Supported allowed) :
    (env.rename (ρ ∘ Fin.succ)).Supported allowed := by
  have earlier : (env.weaken.rename ρ).Supported allowed := support.1
  simpa only [Environment.weaken, Environment.rename_comp] using earlier

mutual
  private theorem ValidType.supportedAfter {context : SemanticContext n} {allowed : Fin m → Prop}
      (valid : ValidType context type) (ρ : Renaming n m)
      (support : (context.values.rename ρ).Supported allowed) :
      (type.rename ρ).Supported allowed :=
    match n, context, type, valid with
    | _, _, _, .formed (.type _ evaluated) => (evaluated.rename ρ).supported support
    | _, _, _, .instantiated _ captured _ evaluated =>
      (evaluated.rename ρ).supported (captured.supportedAfter ρ support)
    | _, _, _, .weakenBind _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.supportedAfter _ support.weakenedPrefix
    | _, _, _, .weakenDefine _ _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.supportedAfter _ support.weakenedPrefix
  termination_by structural valid

  private theorem Denotes.supportedAfter {context : SemanticContext n} {allowed : Fin m → Prop}
      (denotes : Denotes context type value) (ρ : Renaming n m)
      (support : (context.values.rename ρ).Supported allowed) :
      (value.rename ρ).Supported allowed :=
    match n, context, type, value, denotes with
    | _, _, _, _, .checked _ evaluated | _, _, _, _, .synthesized _ evaluated =>
      (evaluated.rename ρ).supported support
    | _, _, _, _, .instantiated _ captured _ _ _ evaluated =>
      (evaluated.rename ρ).supported (captured.supportedAfter ρ support)
    | _, _, _, _, .weakenBind _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.supportedAfter _ support.weakenedPrefix
    | _, _, _, _, .weakenDefine _ _ prior => by
      simpa only [Value.weaken, Value.rename_comp] using prior.supportedAfter _ support.weakenedPrefix
  termination_by structural denotes

  private theorem Instantiates.supportedAfter {context : SemanticContext n} {allowed : Fin m → Prop}
      (captured : Instantiates context telescope env) (ρ : Renaming n m)
      (support : (context.values.rename ρ).Supported allowed) :
      (env.rename ρ).Supported allowed :=
    match captured with
    | .empty => trivial
    | .bind prior _ argument => ⟨prior.supportedAfter ρ support, argument.supportedAfter ρ support⟩
    | .define prior evaluated =>
      let earlier := prior.supportedAfter ρ support
      ⟨earlier, (evaluated.rename ρ).supported earlier⟩
  termination_by structural captured
end

theorem ValidType.supported {context : SemanticContext n} (valid : ValidType context type)
    (support : context.values.Supported allowed) : type.Supported allowed := by
  simpa only [Value.rename_id] using valid.supportedAfter id
    (by simpa only [Environment.rename_id] using support)

theorem Instantiates.supported {context : SemanticContext n} {env : Environment n slots}
    (captured : Instantiates context telescope env)
    (support : context.values.Supported allowed) : env.Supported allowed := by
  simpa only [Environment.rename_id] using captured.supportedAfter id
    (by simpa only [Environment.rename_id] using support)

theorem FormsFamily.supportedValue {context : SemanticContext n}
    (formed : FormsFamily context expression domain term motive level)
    (support : context.values.Supported allowed) : motive.Supported allowed :=
  match formed with
  | .lam _ => support
  | .synth _ _ _ evaluated => evaluated.supported support

/-- The type computed by synthesis uses only the slots available to the
    original context's values and types. -/
theorem Synthesizes.supportedType {context : SemanticContext n}
    (typed : Synthesizes context expression term type)
    (types : context.types.Supported allowed) (values : context.values.Supported allowed) :
    type.Supported allowed :=
  match typed with
  | .var slot => types.lookup slot
  | .universe _ | .nat | .atom | .trivial | .absurd | .pi .. | .sigma .. | .eq .. => True.intro
  | .ann (.type _ evaluated) _ | .indAbsurd _ (.type _ evaluated) => evaluated.supported values
  | .app function _ evaluated applied =>
    applied.supported (function.supportedType types values).2 (evaluated.supported values)
  | .car pair => (pair.supportedType types values).1
  | .cdr pair evaluated projected applied =>
    applied.supported (pair.supportedType types values).2 (projected.supported (evaluated.supported values))
  | .indNat _ motive _ _ _ evaluated applied =>
    applied.supported (motive.supportedValue values) (evaluated.supported values)
  | .replace proof motive _ _ applied =>
    applied.supported (motive.supportedValue values) (proof.supportedType types values).2.2
termination_by structural typed

theorem SemanticContext.WellFormed.supported {context : SemanticContext n}
    (wf : context.WellFormed) :
    context.values.Supported context.Reflected ∧ context.types.Supported context.Reflected := by
  induction wf with
  | empty => exact ⟨trivial, trivial⟩
  | @bind _ prior type _ valid ih =>
    have shift : ∀ slot, prior.Reflected slot → (prior.bind type).Reflected slot.succ :=
      fun _ => SemanticContext.Reflected.extendScope rfl
    have domain := (valid.supported ih.1).rename Fin.succ shift
    exact ⟨⟨ih.1.rename Fin.succ shift, domain, ⟨_, rfl⟩⟩, ih.2.rename Fin.succ shift, domain⟩
  | @defineChecked _ prior _ _ type _ _ _ value _ formation _ evaluated ih =>
    have shift : ∀ slot, prior.Reflected slot → (prior.define type value).Reflected slot.succ :=
      fun _ => SemanticContext.Reflected.extendScope rfl
    have domain := (ValidType.formed formation).supported ih.1
    exact ⟨⟨ih.1.rename Fin.succ shift, (evaluated.supported ih.1).rename Fin.succ shift⟩,
      ih.2.rename Fin.succ shift, domain.rename Fin.succ shift⟩
  | @define _ prior _ _ type value _ typed evaluated ih =>
    have shift : ∀ slot, prior.Reflected slot → (prior.define type value).Reflected slot.succ :=
      fun _ => SemanticContext.Reflected.extendScope rfl
    exact ⟨⟨ih.1.rename Fin.succ shift, (evaluated.supported ih.1).rename Fin.succ shift⟩,
      ih.2.rename Fin.succ shift, (typed.supportedType ih.2 ih.1).rename Fin.succ shift⟩

theorem Environment.Reevaluates.agreesWithValues {context : SemanticContext n}
    {assignment env : Environment m n} (replay : Environment.Reevaluates assignment context.values env)
    (slot : Fin n) (reflected : context.Reflected slot) : assignment.lookup slot = env.lookup slot := by
  obtain ⟨type, reflected⟩ := reflected
  have run := replay.lookup slot
  rw [reflected] at run
  exact (Value.Reevaluates.neutral (.var slot) (stored := type)).deterministic run

end Tartlet.Semantics

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- Replaying a well-formed context supplies an assignment for the same
    context. Definition slots may change when we switch assignments,
    since ambient references use only the slots introduced by bindings. -/
theorem RelatedSubstitution.useValues {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context s t leftEnv rightEnv)
    (values : context.values.Supported context.Reflected)
    (types : context.types.Supported context.Reflected) :
    RelatedSubstitution equality context leftEnv rightEnv leftEnv rightEnv := by
  have agreeLeft := substitution.leftReevaluation.agreesWithValues
  have agreeRight := substitution.rightReevaluation.agreesWithValues
  refine ⟨substitution.leftReevaluation.agreeOn values agreeLeft,
    substitution.rightReevaluation.agreeOn values agreeRight, ?_⟩
  intro slot
  obtain ⟨_, _, relation, level, left, right, model, member⟩ := substitution.lookup slot
  exact ⟨_, _, relation, level, left.agreeOn (types.lookup slot) agreeLeft,
    right.agreeOn (types.lookup slot) agreeRight, model, member⟩

end Tartlet.Proofs
