import Tartlet.Proofs.Equality
import Tartlet.Proofs.Reevaluation
import Tartlet.Semantics.ContextInterpretation

/-!
# Related substitutions for typing contexts

An assignment replaces ambient neutrals. The resulting lexical
environments must agree with reevaluation of the original context. Each
slot also gives an interpretation of its type and membership of its
two substituted values at that interpretation.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def RelatedTypeAt (equality : EqualityInterpretation) (leftAssignment rightAssignment : Environment m n)
    (type : Value n) : Prop :=
  ∃ (A B : Value m) (relation : RelatedCandidate A B) (level : Nat),
    Value.Reevaluates leftAssignment type A ∧ Value.Reevaluates rightAssignment type B ∧
    InterpretedAt equality level relation

def RelatedValueAt (equality : EqualityInterpretation)
    (leftAssignment rightAssignment : Environment m n) (type : Value n) (left right : Value m) : Prop :=
  ∃ (A B : Value m) (relation : RelatedCandidate A B) (level : Nat),
    Value.Reevaluates leftAssignment type A ∧ Value.Reevaluates rightAssignment type B ∧
    InterpretedAt equality level relation ∧ relation.holds id left right

theorem RelatedValueAt.type {s t : Environment m n} {type : Value n}
    (related : RelatedValueAt equality s t type a b) :
    RelatedTypeAt equality s t type := by
  obtain ⟨_, _, relation, level, left, right, model, _⟩ := related
  exact ⟨_, _, relation, level, left, right, model⟩

theorem RelatedTypeAt.beforeExtension {type : Value n} {s t : Environment m n}
    (related : RelatedTypeAt equality (s.extend a) (t.extend b) type.weaken) :
    RelatedTypeAt equality s t type := by
  obtain ⟨_, _, relation, level, left, right, model⟩ := related
  exact ⟨_, _, relation, level, left.pullback type Fin.succ (fun _ => rfl),
    right.pullback type Fin.succ (fun _ => rfl), model⟩

theorem RelatedTypeAt.nat {s t : Environment m n} :
    RelatedTypeAt equality s t .nat :=
  ⟨_, _, RelatedCandidate.nat, 0, .nat, .nat, .nat⟩

theorem RelatedTypeAt.absurd {s t : Environment m n} :
    RelatedTypeAt equality s t .absurd :=
  ⟨_, _, RelatedCandidate.absurd, 0, .absurd, .absurd, .absurd⟩

theorem RelatedValueAt.member {leftAssignment rightAssignment : Environment m n} {type : Value n}
    {relation : RelatedCandidate A B}
    (related : RelatedValueAt equality leftAssignment rightAssignment type a b)
    (leftReplay : Value.Reevaluates leftAssignment type A)
    (rightReplay : Value.Reevaluates rightAssignment type B)
    (model : InterpretedAt equality level relation) :
    relation.holds id a b := by
  obtain ⟨_, _, _, _, left, right, interpreted, holds⟩ := related
  cases leftReplay.deterministic left
  cases rightReplay.deterministic right
  cases model.unique interpreted
  exact holds

structure RelatedSubstitution (equality : EqualityInterpretation) (context : SemanticContext n)
    (leftAssignment rightAssignment leftEnv rightEnv : Environment m n) : Prop where
  leftReevaluation : Environment.Reevaluates leftAssignment context.values leftEnv
  rightReevaluation : Environment.Reevaluates rightAssignment context.values rightEnv
  lookup : ∀ slot, RelatedValueAt equality leftAssignment rightAssignment
    (context.types.lookup slot) (leftEnv.lookup slot) (rightEnv.lookup slot)

theorem RelatedSubstitution.empty :
    RelatedSubstitution equality .empty
      (.empty : Environment m 0) .empty .empty .empty :=
  ⟨.empty, .empty, fun slot => Fin.elim0 slot⟩

theorem RelatedValueAt.underExtension {type : Value n}
    {leftAssignment rightAssignment : Environment m n}
    (related : RelatedValueAt equality leftAssignment rightAssignment type left right)
    (leftArgument rightArgument : Value m) :
    RelatedValueAt equality (leftAssignment.extend leftArgument)
      (rightAssignment.extend rightArgument) type.weaken left right := by
  obtain ⟨_, _, _, _, leftReplay, rightReplay, model, member⟩ := related
  exact ⟨_, _, _, _, leftReplay.underExtension leftArgument,
    rightReplay.underExtension rightArgument, model, member⟩

theorem RelatedValueAt.beforeExtension {type : Value n} {s t : Environment m n}
    (related : RelatedValueAt equality (s.extend a) (t.extend b) type.weaken left right) :
    RelatedValueAt equality s t type left right := by
  obtain ⟨_, _, _, _, leftReplay, rightReplay, model, member⟩ := related
  exact ⟨_, _, _, _, leftReplay.pullback type Fin.succ (fun _ => rfl),
    rightReplay.pullback type Fin.succ (fun _ => rfl), model, member⟩

theorem RelatedValueAt.rename {type : Value n} {leftAssignment rightAssignment : Environment m n}
    (related : RelatedValueAt equality leftAssignment rightAssignment type left right)
    (ρ : Renaming m k) :
    RelatedValueAt equality (leftAssignment.rename ρ) (rightAssignment.rename ρ)
      type (left.rename ρ) (right.rename ρ) := by
  obtain ⟨_, _, relation, _, leftReplay, rightReplay, model, member⟩ := related
  have leftRenamed := leftReplay.reindex id ρ (σ' := leftAssignment.rename ρ)
    (Environment.lookup_rename leftAssignment ρ)
  have rightRenamed := rightReplay.reindex id ρ (σ' := rightAssignment.rename ρ)
    (Environment.lookup_rename rightAssignment ρ)
  simp only [Value.rename_id] at leftRenamed rightRenamed
  exact ⟨_, _, relation.reindex ρ, _, leftRenamed, rightRenamed,
    model.reindex ρ, relation.relatedAfterRename ρ member⟩

theorem RelatedSubstitution.rename {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (ρ : Renaming m k) :
    RelatedSubstitution equality context (leftAssignment.rename ρ) (rightAssignment.rename ρ)
      (leftEnv.rename ρ) (rightEnv.rename ρ) := by
  have leftRenamed := substitution.leftReevaluation.reindex id ρ (σ' := leftAssignment.rename ρ)
    (Environment.lookup_rename leftAssignment ρ)
  have rightRenamed := substitution.rightReevaluation.reindex id ρ (σ' := rightAssignment.rename ρ)
    (Environment.lookup_rename rightAssignment ρ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Environment.rename_id] using leftRenamed
  · simpa only [Environment.rename_id] using rightRenamed
  · intro slot
    simpa only [Environment.lookup_rename] using (substitution.lookup slot).rename ρ

theorem RelatedSubstitution.bind {context : SemanticContext n} {leftAssignment rightAssignment : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (argument : RelatedValueAt equality leftAssignment rightAssignment type left right) :
    RelatedSubstitution equality (context.bind type) (leftAssignment.extend left) (rightAssignment.extend right)
      (leftEnv.extend left) (rightEnv.extend right) := by
  refine ⟨.extend (substitution.leftReevaluation.underExtension left) (.neutral (.var 0)),
    .extend (substitution.rightReevaluation.underExtension right) (.neutral (.var 0)), ?_⟩
  intro slot
  refine Fin.cases (argument.underExtension left right) (fun prior => ?_) slot
  simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_succ, Environment.weaken,
    Environment.lookup_rename, Value.weaken] using (substitution.lookup prior).underExtension left right

/-- Earlier slots of any context extension still form a substitution
    when its last slot is dropped. -/
theorem RelatedSubstitution.beforeExtension {context : SemanticContext n}
    {extended : SemanticContext (n + 1)} {extraType : Value n} {extraValue : Value (n + 1)}
    {s t env env' : Environment m n}
    (substitution : RelatedSubstitution equality extended
      (s.extend a) (t.extend b) (env.extend x) (env'.extend y))
    (types : extended.types = context.types.weaken.extend extraType.weaken)
    (values : extended.values = context.values.weaken.extend extraValue) :
    RelatedSubstitution equality context s t env env' := by
  refine ⟨?_, ?_, ?_⟩
  · have run := substitution.leftReevaluation
    rw [values] at run
    cases run with
    | extend prior _ => exact prior.pullback context.values Fin.succ (fun _ => rfl)
  · have run := substitution.rightReevaluation
    rw [values] at run
    cases run with
    | extend prior _ => exact prior.pullback context.values Fin.succ (fun _ => rfl)
  · intro slot
    have member := substitution.lookup slot.succ
    simp only [types, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename] at member
    exact member.beforeExtension

theorem RelatedSubstitution.beforeBind {context : SemanticContext n}
    {s t env env' : Environment m n}
    (substitution : RelatedSubstitution equality (context.bind type)
      (s.extend a) (t.extend b) (env.extend x) (env'.extend y)) :
    RelatedSubstitution equality context s t env env' :=
  substitution.beforeExtension (extraType := type) (extraValue := type.freshNeutral) rfl rfl

/-- The reflected source variable is replaced by the value in the last
    slot of the assignment, at the replayed domain. -/
theorem RelatedSubstitution.bindArgument {context : SemanticContext n}
    {s t env env' : Environment m n}
    (substitution : RelatedSubstitution equality (context.bind type)
      (s.extend a) (t.extend b) (env.extend x) (env'.extend y)) :
    RelatedValueAt equality s t type a b := by
  have left := substitution.leftReevaluation.lookup (0 : Fin (n + 1))
  have right := substitution.rightReevaluation.lookup (0 : Fin (n + 1))
  have member := substitution.lookup (0 : Fin (n + 1))
  change Value.Reevaluates (s.extend a) type.freshNeutral x at left
  change Value.Reevaluates (t.extend b) type.freshNeutral y at right
  have leftEq := left.deterministic (.neutral (.var 0))
  have rightEq := right.deterministic (.neutral (.var 0))
  change x = a at leftEq
  change y = b at rightEq
  cases leftEq
  cases rightEq
  exact (show RelatedValueAt equality (s.extend a) (t.extend b) type.weaken a b from member).beforeExtension

theorem RelatedSubstitution.define {context : SemanticContext n} {leftAssignment rightAssignment : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (body : RelatedValueAt equality leftAssignment rightAssignment type left right)
    (leftReplay : Value.Reevaluates leftAssignment value left)
    (rightReplay : Value.Reevaluates rightAssignment value right) :
    RelatedSubstitution equality (context.define type value)
      (leftAssignment.extend left) (rightAssignment.extend right) (leftEnv.extend left) (rightEnv.extend right) := by
  refine ⟨.extend (substitution.leftReevaluation.underExtension left) (leftReplay.underExtension left),
    .extend (substitution.rightReevaluation.underExtension right) (rightReplay.underExtension right), ?_⟩
  intro slot
  refine Fin.cases (body.underExtension left right) (fun prior => ?_) slot
  simpa only [SemanticContext.define, Environment.lookup, Fin.cases_succ, Environment.weaken,
    Environment.lookup_rename, Value.weaken] using (substitution.lookup prior).underExtension left right

/-- A lexical term evaluates in both substitutions to related results at
    the reevaluated types of its original typing judgment. -/
def RelatedEvaluation (equality : EqualityInterpretation)
    (leftAssignment rightAssignment leftEnv rightEnv : Environment m n) (term : Term n) (type : Value n) : Prop :=
  ∃ left right, Evaluates leftEnv term left ∧ Evaluates rightEnv term right ∧
    RelatedValueAt equality leftAssignment rightAssignment type left right

theorem RelatedSubstitution.var {context : SemanticContext n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (slot : Fin n) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.var slot)
      (context.types.lookup slot) :=
  ⟨_, _, .var slot, .var slot, substitution.lookup slot⟩

theorem RelatedEvaluation.annotation {leftAssignment : Environment m n}
    (evaluation : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv term type)
    (annotation : Term n) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.the annotation term) type := by
  obtain ⟨_, _, left, right, related⟩ := evaluation
  exact ⟨_, _, .the _ left, .the _ right, related⟩

end Tartlet.Proofs
