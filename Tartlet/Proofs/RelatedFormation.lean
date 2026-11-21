import Tartlet.Proofs.RelatedSubstitution

/-!
# Formation under related substitutions

A formed type evaluates on both sides to interpreted type values at its
formation level. For a dependent binder, the body formation is used again
after renaming and substituting any related pair of arguments.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def RelatedFormation (equality : EqualityInterpretation) (leftEnv rightEnv : Environment m n)
    (term : Term n) (level : Nat) : Prop :=
  ∃ (left right : Value m) (relation : RelatedCandidate left right),
    Evaluates leftEnv term left ∧ Evaluates rightEnv term right ∧ InterpretedAt equality level relation

theorem RelatedFormation.typeAt {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n}
    (formation : RelatedFormation equality leftEnv rightEnv term level)
    (substitution : RelatedSubstitution equality context s t leftEnv rightEnv)
    (original : Evaluates context.values term type) :
    RelatedTypeAt equality s t type := by
  obtain ⟨_, _, relation, left, right, model⟩ := formation
  exact ⟨_, _, relation, level, original.reevaluates left substitution.leftReevaluation,
    original.reevaluates right substitution.rightReevaluation, model⟩

theorem RelatedEvaluation.formation {leftAssignment rightAssignment : Environment m n}
    (evaluation : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv term (.universe level)) :
    RelatedFormation equality leftEnv rightEnv term level := by
  obtain ⟨left, right, leftEval, rightEval, _, _, relation, _, leftReplay, rightReplay, model, holds⟩ :=
    evaluation
  cases leftReplay
  cases rightReplay
  have universeModel : InterpretedAt equality (level + 1)
      ((universeCodeAt equality level).relation (n := m)) :=
    .sort (Nat.lt_succ_self level)
  cases model.unique universeModel
  obtain ⟨candidate, interpreted⟩ := (universeCodeAt_holds equality level id left right).mp holds
  exact ⟨left, right, candidate, leftEval, rightEval, interpreted⟩

theorem RelatedFormation.evaluation {leftAssignment rightAssignment : Environment m n}
    (formation : RelatedFormation equality leftEnv rightEnv term level) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv term (.universe level) := by
  obtain ⟨left, right, relation, leftEval, rightEval, interpreted⟩ := formation
  refine ⟨left, right, leftEval, rightEval, _, _, (universeCodeAt equality level).relation, level + 1,
    .universe, .universe, .sort (Nat.lt_succ_self level), ?_⟩
  exact (universeCodeAt_holds equality level id left right).mpr ⟨relation, interpreted⟩

theorem RelatedFormation.universe {leftEnv rightEnv : Environment m n} (level : Nat) :
    RelatedFormation equality leftEnv rightEnv (.universe level) (level + 1) :=
  ⟨_, _, (universeCodeAt equality level).relation, .universe level, .universe level,
    .sort (Nat.lt_succ_self level)⟩

theorem RelatedFormation.nat {leftEnv rightEnv : Environment m n} :
    RelatedFormation equality leftEnv rightEnv .nat 0 :=
  ⟨_, _, RelatedCandidate.nat, .nat, .nat, .nat⟩

theorem RelatedFormation.atom {leftEnv rightEnv : Environment m n} :
    RelatedFormation equality leftEnv rightEnv .atom 0 :=
  ⟨_, _, RelatedCandidate.atom, .atom, .atom, .atom⟩

theorem RelatedFormation.trivialType {leftEnv rightEnv : Environment m n} :
    RelatedFormation equality leftEnv rightEnv .trivial 0 :=
  ⟨_, _, RelatedCandidate.trivialType, .trivial, .trivial, .trivial⟩

theorem RelatedFormation.absurd {leftEnv rightEnv : Environment m n} :
    RelatedFormation equality leftEnv rightEnv .absurd 0 :=
  ⟨_, _, RelatedCandidate.absurd, .absurd, .absurd, .absurd⟩

/-- Instantiate a dependent codomain with any related pair of values. -/
private theorem relatedCodomains {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    {leftType rightType : Value m} (domain : RelatedCandidate leftType rightType)
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (originalDomain : Evaluates context.values domainTerm type)
    (leftDomain : Evaluates leftEnv domainTerm leftType) (rightDomain : Evaluates rightEnv domainTerm rightType)
    (domainModel : InterpretedAt equality domainLevel domain)
    (bodyFormation : ∀ {k} {s t env env' : Environment k (n + 1)},
      RelatedSubstitution equality (context.bind type) s t env env' →
      RelatedFormation equality env env' body level) :
    ∃ family : RelatedClosureFamily domain (.syntax leftEnv body) (.syntax rightEnv body),
      ∀ {k} {ρ : Renaming m k} {a b} (related : domain.holds ρ a b),
        InterpretedAt equality level (family.fiber related).relation := by
  have atArguments {k} {ρ : Renaming m k} {a b : Value k} (related : domain.holds ρ a b) :
      ∃ out : RelatedFiber k,
        AppliesClosure ((.syntax leftEnv body : Closure m).rename ρ) a out.left ∧
        AppliesClosure ((.syntax rightEnv body : Closure m).rename ρ) b out.right ∧
        InterpretedAt equality level out.relation := by
    have renamed := substitution.rename ρ
    have argument : RelatedValueAt equality (leftAssignment.rename ρ) (rightAssignment.rename ρ) type a b :=
      ⟨_, _, domain.reindex ρ, domainLevel,
        originalDomain.reevaluates (leftDomain.rename ρ) renamed.leftReevaluation,
        originalDomain.reevaluates (rightDomain.rename ρ) renamed.rightReevaluation,
        domainModel.reindex ρ, related⟩
    obtain ⟨_, _, interpreted, left, right, model⟩ := bodyFormation (renamed.bind argument)
    exact ⟨⟨_, _, interpreted⟩, .beta left, .beta right, model⟩
  let family : RelatedClosureFamily domain (.syntax leftEnv body) (.syntax rightEnv body) :=
    { fiber := fun related => Classical.choose (atArguments related)
      leftApplies := fun related => (Classical.choose_spec (atArguments related)).1
      rightApplies := fun related => (Classical.choose_spec (atArguments related)).2.1 }
  exact ⟨family, fun related => (Classical.choose_spec (atArguments related)).2.2⟩

theorem RelatedFormation.pi {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (originalDomain : Evaluates context.values domainTerm type)
    (domain : RelatedFormation equality leftEnv rightEnv domainTerm i)
    (body : ∀ {k} {s t env env' : Environment k (n + 1)},
      RelatedSubstitution equality (context.bind type) s t env env' →
      RelatedFormation equality env env' bodyTerm j) :
    RelatedFormation equality leftEnv rightEnv (.pi domainTerm bodyTerm) (max i j) := by
  obtain ⟨_, _, relation, leftDomain, rightDomain, domainModel⟩ := domain
  obtain ⟨family, fiberModels⟩ :=
    relatedCodomains relation substitution originalDomain leftDomain rightDomain domainModel body
  exact ⟨_, _, relation.pi family, .pi _ leftDomain, .pi _ rightDomain,
    .pi (domainModel.raise (Nat.le_max_left _ _))
      (fun related => (fiberModels related).raise (Nat.le_max_right _ _))⟩

theorem RelatedFormation.sigma {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (originalDomain : Evaluates context.values domainTerm type)
    (domain : RelatedFormation equality leftEnv rightEnv domainTerm i)
    (body : ∀ {k} {s t env env' : Environment k (n + 1)},
      RelatedSubstitution equality (context.bind type) s t env env' →
      RelatedFormation equality env env' bodyTerm j) :
    RelatedFormation equality leftEnv rightEnv (.sigma domainTerm bodyTerm) (max i j) := by
  obtain ⟨_, _, relation, leftDomain, rightDomain, domainModel⟩ := domain
  obtain ⟨family, fiberModels⟩ :=
    relatedCodomains relation substitution originalDomain leftDomain rightDomain domainModel body
  exact ⟨_, _, relation.sigma family, .sigma _ leftDomain, .sigma _ rightDomain,
    .sigma (domainModel.raise (Nat.le_max_left _ _))
      (fun related => (fiberModels related).raise (Nat.le_max_right _ _))⟩

theorem RelatedFormation.equality {context : SemanticContext n}
    {equality : EqualityInterpretation}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (originalCarrier : Evaluates context.values carrierTerm carrier)
    (formation : RelatedFormation equality leftEnv rightEnv carrierTerm level)
    (initial : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv initialTerm carrier)
    (final : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv finalTerm carrier) :
    RelatedFormation equality leftEnv rightEnv (.eq carrierTerm initialTerm finalTerm) level := by
  obtain ⟨_, _, relation, leftCarrier, rightCarrier, carrierModel⟩ := formation
  have leftReplay := originalCarrier.reevaluates leftCarrier substitution.leftReevaluation
  have rightReplay := originalCarrier.reevaluates rightCarrier substitution.rightReevaluation
  obtain ⟨_, _, leftInitial, rightInitial, _, _, _, _, initialCarrierLeft, initialCarrierRight,
    initialModel, initialRelated⟩ := initial
  obtain ⟨_, _, leftFinal, rightFinal, _, _, _, _, finalCarrierLeft, finalCarrierRight,
    finalModel, finalRelated⟩ := final
  cases leftReplay.deterministic initialCarrierLeft
  cases rightReplay.deterministic initialCarrierRight
  cases leftReplay.deterministic finalCarrierLeft
  cases rightReplay.deterministic finalCarrierRight
  cases carrierModel.unique initialModel
  cases carrierModel.unique finalModel
  exact ⟨_, _, _, .eq leftCarrier leftInitial leftFinal, .eq rightCarrier rightInitial rightFinal,
    .eq carrierModel initialRelated finalRelated⟩

end Tartlet.Proofs
