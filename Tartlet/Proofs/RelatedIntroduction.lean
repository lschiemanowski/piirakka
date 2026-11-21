import Tartlet.Proofs.RelatedFormation

/-!
# Introduction under related substitutions

For a lambda, opening the source type at a fresh neutral and applying the
substituted codomains must give corresponding types. Reevaluation proves
this correspondence before the related body computation is used.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem RelatedEvaluation.lambda {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (expected : RelatedTypeAt equality leftAssignment rightAssignment (.pi A C))
    (opened : AppliesClosure C.weaken A.freshNeutral bodyType)
    (body : ∀ {k} {s t env env' : Environment k (n + 1)},
      RelatedSubstitution equality (context.bind A) s t env env' →
      RelatedTypeAt equality s t bodyType →
      RelatedEvaluation equality s t env env' bodyTerm bodyType) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.lam bodyTerm) (.pi A C) := by
  obtain ⟨_, _, _, _, leftType, rightType, model⟩ := expected
  cases leftType with
  | pi leftDomain leftCodomain =>
    cases rightType with
    | pi rightDomain rightCodomain =>
      cases model with
      | pi domainModel fiberModels =>
        rename_i domain family
        refine ⟨_, _, .lam _, .lam _, _, _, domain.pi family, _,
          .pi leftDomain leftCodomain, .pi rightDomain rightCodomain, .pi domainModel fiberModels, ?_⟩
        intro k ρ a b arguments
        have renamed := substitution.rename ρ
        have leftDomain' := leftDomain.reindex id ρ (σ' := leftAssignment.rename ρ)
          (Environment.lookup_rename leftAssignment ρ)
        have rightDomain' := rightDomain.reindex id ρ (σ' := rightAssignment.rename ρ)
          (Environment.lookup_rename rightAssignment ρ)
        have leftCodomain' := leftCodomain.reindex id ρ (σ' := leftAssignment.rename ρ)
          (Environment.lookup_rename leftAssignment ρ)
        have rightCodomain' := rightCodomain.reindex id ρ (σ' := rightAssignment.rename ρ)
          (Environment.lookup_rename rightAssignment ρ)
        simp only [Value.rename_id] at leftDomain' rightDomain'
        simp only [Closure.rename_id] at leftCodomain' rightCodomain'
        have bound := renamed.bind
          (show RelatedValueAt equality (leftAssignment.rename ρ) (rightAssignment.rename ρ) A a b from
            ⟨_, _, domain.reindex ρ, _, leftDomain', rightDomain', domainModel.reindex ρ, arguments⟩)
        have leftBody := opened.reevaluates (family.leftApplies arguments)
          (.lam (leftCodomain'.underExtension a)) (.neutral (.var 0))
        have rightBody := opened.reevaluates (family.rightApplies arguments)
          (.lam (rightCodomain'.underExtension b)) (.neutral (.var 0))
        have fiber := fiberModels arguments
        obtain ⟨_, _, left, right, related⟩ := body bound
          ⟨_, _, (family.fiber arguments).relation, _, leftBody, rightBody, fiber⟩
        exact ⟨_, _, .beta left, .beta right, related.member leftBody rightBody fiber⟩

theorem RelatedEvaluation.zero {leftAssignment rightAssignment leftEnv rightEnv : Environment m n} :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv .zero .nat :=
  ⟨.zero, .zero, .zero, .zero, .nat, .nat, RelatedCandidate.nat, 0, .nat, .nat, .nat, .zero⟩

theorem RelatedEvaluation.sole {leftAssignment rightAssignment leftEnv rightEnv : Environment m n} :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv .sole .trivial :=
  ⟨.sole, .sole, .sole, .sole, .trivial, .trivial, RelatedCandidate.trivialType, 0,
    .trivial, .trivial, .trivial, .sole, .sole⟩

theorem RelatedEvaluation.quote {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (symbol : String) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.quote symbol) .atom :=
  ⟨_, _, .quote symbol, .quote symbol, .atom, .atom, RelatedCandidate.atom, 0,
    .atom, .atom, .atom, .quote symbol⟩

theorem RelatedEvaluation.add1 {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (predecessor : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv term .nat) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.add1 term) .nat := by
  obtain ⟨_, _, left, right, _, _, _, _, leftReplay, rightReplay, model, related⟩ := predecessor
  cases leftReplay
  cases rightReplay
  cases model
  exact ⟨_, _, .add1 left, .add1 right, _, _, RelatedCandidate.nat, 0, .nat, .nat, .nat, .add1 related⟩

theorem RelatedEvaluation.pair {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (expected : RelatedTypeAt equality leftAssignment rightAssignment (.sigma A C))
    (originalFirst : Evaluates context.values firstTerm first)
    (opened : AppliesClosure C first secondType)
    (head : RelatedTypeAt equality leftAssignment rightAssignment A →
      RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv firstTerm A)
    (tail : RelatedTypeAt equality leftAssignment rightAssignment secondType →
      RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv secondTerm secondType) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv
      (.cons firstTerm secondTerm) (.sigma A C) := by
  obtain ⟨_, _, _, _, leftType, rightType, model⟩ := expected
  cases leftType with
  | sigma leftDomain leftCodomain =>
    cases rightType with
    | sigma rightDomain rightCodomain =>
      cases model with
      | sigma domainModel fiberModels =>
        rename_i domain family
        obtain ⟨leftFirst, rightFirst, leftHead, rightHead, headRelated⟩ :=
          head ⟨_, _, domain, _, leftDomain, rightDomain, domainModel⟩
        have firsts := headRelated.member leftDomain rightDomain domainModel
        have leftFiber := family.leftApplies firsts
        have rightFiber := family.rightApplies firsts
        rw [Closure.rename_id] at leftFiber rightFiber
        have leftReplay := opened.reevaluates leftFiber (.lam leftCodomain)
          (originalFirst.reevaluates leftHead substitution.leftReevaluation)
        have rightReplay := opened.reevaluates rightFiber (.lam rightCodomain)
          (originalFirst.reevaluates rightHead substitution.rightReevaluation)
        have fiberModel := fiberModels firsts
        obtain ⟨leftSecond, rightSecond, leftTail, rightTail, tailRelated⟩ :=
          tail ⟨_, _, (family.fiber firsts).relation, _, leftReplay, rightReplay, fiberModel⟩
        have seconds := tailRelated.member leftReplay rightReplay fiberModel
        refine ⟨_, _, .cons leftHead leftTail, .cons rightHead rightTail,
          _, _, domain.sigma family, _, .sigma leftDomain leftCodomain,
          .sigma rightDomain rightCodomain, .sigma domainModel fiberModels, ?_⟩
        intro k ρ
        have firsts' := domain.relatedAfterRename ρ firsts
        let old := family.fiber firsts
        let renamed : RelatedFiber k := ⟨old.left.rename ρ, old.right.rename ρ, old.relation.reindex ρ⟩
        have sameFiber : renamed = family.fiber firsts' :=
          RelatedFiber.eq_of_interpreted
            ((leftFiber.rename ρ).deterministic (family.leftApplies firsts'))
            ((rightFiber.rename ρ).deterministic (family.rightApplies firsts'))
            (fiberModel.reindex ρ) (fiberModels firsts')
        refine ⟨_, _, .pair, .pair, firsts', _, _, .pair, .pair, ?_⟩
        rw [← sameFiber]
        exact old.relation.relatedAfterRename ρ seconds

end Tartlet.Proofs
