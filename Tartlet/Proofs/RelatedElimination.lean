import Tartlet.Proofs.RelatedFormation

/-!
# Elimination under related substitutions

For applications and projections, reevaluation identifies the type
components with those obtained from the related function or pair.
Uniqueness of interpretation lets the argument or first projection be
used at the dependent fiber.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem RelatedEvaluation.application {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (function : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv functionTerm (.pi A C))
    (argument : RelatedTypeAt equality leftAssignment rightAssignment A →
      RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv argumentTerm A)
    (originalArgument : Evaluates context.values argumentTerm a)
    (originalType : AppliesClosure C a resultType) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv
      (.app functionTerm argumentTerm) resultType := by
  obtain ⟨_, _, leftFunction, rightFunction, _, _, _, _, leftFunctionType, rightFunctionType, model, functions⟩ :=
    function
  cases leftFunctionType with
  | pi leftDomain leftCodomain =>
    cases rightFunctionType with
    | pi rightDomain rightCodomain =>
      cases model with
      | pi domainModel fiberModel =>
        rename_i domain family
        obtain ⟨_, _, leftArgument, rightArgument, argValues⟩ :=
          argument ⟨_, _, domain, _, leftDomain, rightDomain, domainModel⟩
        have arguments := argValues.member leftDomain rightDomain domainModel
        obtain ⟨_, _, leftApplied, rightApplied, results⟩ :=
          RelatedCandidate.pi_apply functions arguments
        have leftFiber := family.leftApplies arguments
        have rightFiber := family.rightApplies arguments
        rw [Closure.rename_id] at leftFiber rightFiber
        have leftReplay := originalType.reevaluates leftFiber (.lam leftCodomain)
          (originalArgument.reevaluates leftArgument substitution.leftReevaluation)
        have rightReplay := originalType.reevaluates rightFiber (.lam rightCodomain)
          (originalArgument.reevaluates rightArgument substitution.rightReevaluation)
        exact ⟨_, _, .app leftFunction leftArgument leftApplied, .app rightFunction rightArgument rightApplied,
          _, _, (family.fiber arguments).relation, _, leftReplay, rightReplay, fiberModel arguments, results⟩

theorem RelatedEvaluation.first {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (pair : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv pairTerm (.sigma A C)) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.car pairTerm) A := by
  obtain ⟨_, _, leftPair, rightPair, _, _, _, _, leftPairType, rightPairType, model, pairs⟩ := pair
  cases leftPairType with
  | sigma leftDomain _ =>
    cases rightPairType with
    | sigma rightDomain _ =>
      cases model with
      | sigma domainModel _ =>
        obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, _, _, _⟩ :=
          RelatedCandidate.sigma_project pairs
        exact ⟨_, _, .car leftPair leftFirst, .car rightPair rightFirst,
          _, _, _, _, leftDomain, rightDomain, domainModel, firsts⟩

theorem RelatedEvaluation.second {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (pair : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv pairTerm (.sigma A C))
    (originalPair : Evaluates context.values pairTerm p) (originalFirst : ProjectsFirst p a)
    (originalType : AppliesClosure C a resultType) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv (.cdr pairTerm) resultType := by
  obtain ⟨_, _, leftPair, rightPair, _, _, _, _, leftPairType, rightPairType, model, pairs⟩ := pair
  cases leftPairType with
  | sigma _ leftCodomain =>
    cases rightPairType with
    | sigma _ rightCodomain =>
      cases model with
      | sigma _ fiberModel =>
        rename_i domain family
        obtain ⟨_, _, leftFirst, rightFirst, firsts, _, _, leftSecond, rightSecond, seconds⟩ :=
          RelatedCandidate.sigma_project pairs
        have leftFiber := family.leftApplies firsts
        have rightFiber := family.rightApplies firsts
        rw [Closure.rename_id] at leftFiber rightFiber
        have leftReplay := originalType.reevaluates leftFiber (.lam leftCodomain)
          (originalFirst.reevaluates leftFirst (originalPair.reevaluates leftPair substitution.leftReevaluation))
        have rightReplay := originalType.reevaluates rightFiber (.lam rightCodomain)
          (originalFirst.reevaluates rightFirst (originalPair.reevaluates rightPair substitution.rightReevaluation))
        exact ⟨_, _, .cdr leftPair leftSecond, .cdr rightPair rightSecond,
          _, _, (family.fiber firsts).relation, _, leftReplay, rightReplay, fiberModel firsts, seconds⟩

theorem RelatedEvaluation.indAbsurd {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution equality context leftAssignment rightAssignment leftEnv rightEnv)
    (target : RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv targetTerm .absurd)
    (originalType : Evaluates context.values resultTerm resultType)
    (result : RelatedFormation equality leftEnv rightEnv resultTerm level) :
    RelatedEvaluation equality leftAssignment rightAssignment leftEnv rightEnv
      (.indAbsurd targetTerm resultTerm level) resultType := by
  obtain ⟨_, _, leftEval, rightEval, _, _, _, _, leftReplay, rightReplay, targetModel, related⟩ := target
  cases leftReplay
  cases rightReplay
  cases targetModel
  obtain ⟨leftInhabits, rightInhabits⟩ := related
  cases leftInhabits with
  | neutral leftProof =>
    cases rightInhabits with
    | neutral rightProof =>
      obtain ⟨leftType, rightType, relation, leftResultType, rightResultType, model⟩ := result
      obtain ⟨_, _, leftRead, rightRead, equal⟩ := relation.typesAgree
      have heads := NeutralsAgree.indAbsurd (A := ⟨.universe level, leftType⟩)
        (B := ⟨.universe level, rightType⟩) (i := level) (j := level) leftProof rightProof
        ⟨_, _, .universe level leftRead, .universe level rightRead, equal⟩
      exact ⟨_, _, .indAbsurd level leftEval leftResultType, .indAbsurd level rightEval rightResultType,
        leftType, rightType, relation, level,
        originalType.reevaluates leftResultType substitution.leftReevaluation,
        originalType.reevaluates rightResultType substitution.rightReevaluation,
        model, relation.reflectAtIdentity heads⟩

end Tartlet.Proofs
