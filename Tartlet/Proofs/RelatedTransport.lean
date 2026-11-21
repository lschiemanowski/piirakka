import Tartlet.Proofs.RelatedMotive
import Tartlet.Proofs.RelationLaws

/-!
# Equality transport under related substitutions

Transport computes at the endpoints saved in the proof value. The
typing rule instead uses the expected endpoints. The equality relation
supplies mixed pairs of endpoints so we can compare the corresponding
motive fibers.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem RelatedMotive.restrict {A B X Y : Value n}
    {R : RelatedCandidate A B} {S : RelatedCandidate X Y}
    (motive : RelatedMotive equality R level F G)
    (includes : ∀ {m} (ρ : Renaming n m) {a b}, S.holds ρ a b → R.holds ρ a b) :
    RelatedMotive equality S level F G := by
  intro _ ρ _ _ args
  exact motive ρ (includes ρ args)

private theorem RelatedMotive.mixed_fibers {A B : Value n} {R : RelatedCandidate A B}
    (motive : RelatedMotive .standard R level F G)
    (source : R.holds ρ a c) (target : R.holds ρ b d) (mixed : R.holds ρ a d) :
    (motive.fiber ρ source).relation.holds id x y ↔ (motive.fiber ρ target).relation.holds id x y := by
  have left := (motive.leftApplies ρ source).deterministic (motive.leftApplies ρ mixed)
  have right := (motive.rightApplies ρ mixed).deterministic (motive.rightApplies ρ target)
  exact (InterpretedAt.shared (motive.fiberInterpreted ρ source)
    (motive.fiberInterpreted ρ mixed) (.inl left)).trans
    (InterpretedAt.shared (motive.fiberInterpreted ρ mixed)
      (motive.fiberInterpreted ρ target) (.inr right))

theorem RelatedMotive.transportsAtLevels {A B : Value n} {R : RelatedCandidate A B}
    (motive : RelatedMotive .standard R level F G)
    {initial : R.holds id a c} {final : R.holds id b d}
    (proofs : EqualityEvidence R.holds A B a b c d p q)
    (bases : (motive.fiber id initial).relation.holds id base otherBase) :
    ∃ result otherResult, Transports p F base leftLevel result ∧ Transports q G otherBase rightLevel otherResult ∧
      (motive.fiber id final).relation.holds id result otherResult := by
  cases proofs with
  | same forward _ =>
    exact ⟨_, _, .same, .same, (motive.mixed_fibers initial final forward).mp bases⟩
  | neutral _ _ heads stored includes storedInitial storedFinal sourceF _ targetF _ =>
    let before := includes id storedInitial
    let after := includes id storedFinal
    let baseFiber := motive.fiber id before
    let resultFiber := motive.fiber id after
    have storedBases := (motive.mixed_fibers initial before sourceF).mp bases
    have baseReads := baseFiber.relation.reifyAtIdentity storedBases
    have motiveReads := (stored.pi (motiveCodomains .standard level stored)).reifyAtIdentity
      (motive.restrict includes)
    have spines := heads.replace (i := leftLevel) (j := rightLevel)
      (F := ⟨.pi _ (.constant (.universe leftLevel)), F⟩)
      (G := ⟨.pi _ (.constant (.universe rightLevel)), G⟩)
      (a := ⟨baseFiber.left, base⟩) (b := ⟨baseFiber.right, otherBase⟩)
      (motiveReads.motiveLevels leftLevel rightLevel) baseReads
    have leftBefore := motive.leftApplies id before
    have rightBefore := motive.rightApplies id before
    have leftAfter := motive.leftApplies id after
    have rightAfter := motive.rightApplies id after
    rw [Value.rename_id] at leftBefore rightBefore leftAfter rightAfter
    exact ⟨_, _, .neutral leftBefore leftAfter, .neutral rightBefore rightAfter,
      (motive.mixed_fibers final after targetF).mpr (resultFiber.relation.reflectAtIdentity spines)⟩

theorem RelatedMotive.transports {A B : Value n} {R : RelatedCandidate A B}
    (motive : RelatedMotive .standard R level F G)
    {initial : R.holds id a c} {final : R.holds id b d}
    (proofs : EqualityEvidence R.holds A B a b c d p q)
    (bases : (motive.fiber id initial).relation.holds id base otherBase) :
    ∃ result otherResult, Transports p F base level result ∧ Transports q G otherBase level otherResult ∧
      (motive.fiber id final).relation.holds id result otherResult :=
  motive.transportsAtLevels proofs bases

/-- Related proofs and a related motive suffice for the `replace` rule.
    The replay premises identify the type used for its base and the type
    synthesized for its result. -/
theorem RelatedEvaluation.replace {context : SemanticContext n}
    {leftAssignment rightAssignment leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution .standard context leftAssignment rightAssignment leftEnv rightEnv)
    (proof : RelatedEvaluation .standard leftAssignment rightAssignment leftEnv rightEnv proofTerm (.eq A a b))
    (motive : RelatedTypeAt .standard leftAssignment rightAssignment A →
      RelatedEvaluation .standard leftAssignment rightAssignment leftEnv rightEnv motiveTerm
        (.pi A (.constant (.universe level))))
    (base : RelatedTypeAt .standard leftAssignment rightAssignment baseType →
      RelatedEvaluation .standard leftAssignment rightAssignment leftEnv rightEnv baseTerm baseType)
    (originalMotive : Evaluates context.values motiveTerm motiveValue)
    (originalBase : Applies motiveValue a baseType)
    (originalResult : Applies motiveValue b resultType) :
    RelatedEvaluation .standard leftAssignment rightAssignment leftEnv rightEnv
      (.replace proofTerm motiveTerm baseTerm level) resultType := by
  obtain ⟨_, _, leftProof, rightProof, _, _, _, _, leftType, rightType, model, proofs⟩ := proof
  cases leftType with
  | eq leftDomain leftSource leftTarget =>
    cases rightType with
    | eq rightDomain rightSource rightTarget =>
      cases model with
      | eq domainModel initial final =>
        rename_i domain
        obtain ⟨F, G, leftEval, rightEval, motives⟩ :=
          motive ⟨_, _, domain, _, leftDomain, rightDomain, domainModel⟩
        let motiveRelation := domain.pi (motiveCodomains .standard level domain)
        have motiveModel : InterpretedAt .standard (max _ (level + 1)) motiveRelation :=
          .pi (InterpretedAt.raise domainModel (Nat.le_max_left _ _))
            (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        have motive : RelatedMotive .standard domain level F G :=
          motives.member (.pi leftDomain (.syntax (.extend .empty .universe)))
            (.pi rightDomain (.syntax (.extend .empty .universe))) motiveModel
        have leftMotive := originalMotive.reevaluates leftEval substitution.leftReevaluation
        have rightMotive := originalMotive.reevaluates rightEval substitution.rightReevaluation
        have leftAtSource := motive.leftApplies id initial
        have rightAtSource := motive.rightApplies id initial
        have leftAtTarget := motive.leftApplies id final
        have rightAtTarget := motive.rightApplies id final
        rw [Value.rename_id] at leftAtSource rightAtSource leftAtTarget rightAtTarget
        have leftBaseType := originalBase.reevaluates leftAtSource leftMotive leftSource
        have rightBaseType := originalBase.reevaluates rightAtSource rightMotive rightSource
        have baseModel := motive.fiberInterpreted id initial
        obtain ⟨_, _, leftBase, rightBase, bases⟩ :=
          base ⟨_, _, _, _, leftBaseType, rightBaseType, baseModel⟩
        have baseValues := bases.member leftBaseType rightBaseType baseModel
        change EqualityEvidence domain.holds _ _ _ _ _ _ _ _ at proofs
        simp only [Value.rename_id] at proofs
        obtain ⟨_, _, leftTransport, rightTransport, results⟩ := motive.transports proofs baseValues
        exact ⟨_, _, .replace level leftProof leftEval leftBase leftTransport,
          .replace level rightProof rightEval rightBase rightTransport,
          _, _, (motive.fiber id final).relation, level,
          originalResult.reevaluates leftAtTarget leftMotive leftTarget,
          originalResult.reevaluates rightAtTarget rightMotive rightTarget,
          motive.fiberInterpreted id final, results⟩

end Tartlet.Proofs
