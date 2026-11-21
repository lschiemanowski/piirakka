import Tartlet.Proofs.RelatedMotive
import Tartlet.Proofs.RelationLaws

/-!
# Using a comparison after substitution

These lemmas apply a comparison once the types or endpoints have been
replayed. For synthesis of a motive, the original opening at a fresh
variable also determines the universe of every replayed application.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- Interpret a pair of source types after replaying both in the same
    substitution. This requires typed origins for a general conversion.
    For example, two raw neutral applications can carry different natural
    arguments with stored annotations of `Trivial`. Their arguments both
    read back as `sole`, yet replay passes the original naturals to the
    substituted function. -/
def RelatedTypeComparison (s : Environment m n) (actual expected : Value n) : Prop :=
  ∃ (A B : Value m) (relation : RelatedCandidate A B) (level : Nat),
    Value.Reevaluates s actual A ∧ Value.Reevaluates s expected B ∧ InterpretedAt .standard level relation

/-- Primitive type constants and universes retain their exact value
    during read-back and have no neutral or dependent subexpressions. -/
inductive RigidType : Value n → Prop where
  | nat : RigidType .nat
  | atom : RigidType .atom
  | trivial : RigidType .trivial
  | absurd : RigidType .absurd
  | universe (level : Nat) : RigidType (.universe level)

theorem RigidType.eq_of_agrees {A B : Value n}
    (rigid : RigidType A) (agrees : Conversion.TypesAgree A B) : A = B := by
  obtain ⟨_, _, left, right, equal⟩ := agrees
  cases rigid <;> cases left <;> cases right
  all_goals
    first
    | rfl
    | exact False.elim equal
    | exact congrArg Value.universe equal
    | cases ‹ReadsNeutral _ _› <;> exact False.elim equal

theorem RelatedTypeComparison.of_eq {s : Environment m n} {A B : Value n}
    (same : A = B) (interpreted : RelatedTypeAt .standard s s A) : RelatedTypeComparison s A B := by
  subst B
  exact interpreted

theorem RelatedTypeComparison.of_rigid {s : Environment m n} {A B : Value n}
    (agrees : Conversion.TypesAgree A B) (rigid : RigidType A ∨ RigidType B)
    (interpreted : RelatedTypeAt .standard s s A) : RelatedTypeComparison s A B := by
  rcases rigid with left | right
  · exact .of_eq (left.eq_of_agrees agrees) interpreted
  · exact .of_eq (right.eq_of_agrees agrees.symm).symm interpreted

/-- These spines have no saved operands. Their quotes determine the
    original spines even when the other spine is arbitrary. -/
inductive NeutralProjection : Neutral n → Prop where
  | var (slot : Fin n) : NeutralProjection (.var slot)
  | car : NeutralProjection head → NeutralProjection (.car head)
  | cdr : NeutralProjection head → NeutralProjection (.cdr head)

theorem NeutralProjection.eq_of_reads {p q : Neutral n} (projection : NeutralProjection p)
    (left : ReadsNeutral p lhs) (right : ReadsNeutral q rhs) (equal : NormalEq lhs rhs) :
    p = q := by
  induction projection generalizing q lhs rhs with
  | var =>
    cases left
    cases right <;> first | exact congrArg Neutral.var equal | exact False.elim equal
  | car _ ih =>
    cases left with
    | car first =>
      cases right with
      | car second => exact congrArg Neutral.car (ih first second equal)
      | _ => exact False.elim equal
  | cdr _ ih =>
    cases left with
    | cdr first =>
      cases right with
      | cdr second => exact congrArg Neutral.cdr (ih first second equal)
      | _ => exact False.elim equal

theorem RelatedTypeComparison.of_neutral_projection {s : Environment m n} {p q : Neutral n}
    (projection : NeutralProjection p) (agrees : NeutralsAgree p q)
    (interpreted : RelatedTypeAt .standard s s (.neutral (.universe i) p)) :
    RelatedTypeComparison s (.neutral (.universe i) p) (.neutral (.universe j) q) := by
  obtain ⟨_, _, source, target, equal⟩ := agrees
  cases projection.eq_of_reads source target equal
  obtain ⟨_, _, relation, level, left, right, model⟩ := interpreted
  cases right with
  | neutral resumes => exact ⟨_, _, relation, level, left, .neutral resumes, model⟩

private theorem RelatedTypeAt.left_diagonal {s t : Environment m n} {type : Value n}
    (h : RelatedTypeAt .standard s t type) : RelatedTypeAt .standard s s type := by
  obtain ⟨_, _, relation, _, left, _, interpreted⟩ := h
  obtain ⟨diagonal, model⟩ := InterpretedAt.compose interpreted (InterpretedAt.flip interpreted)
  exact ⟨_, _, diagonal, _, left, left, model⟩

/-- Keeping only one side of a related substitution preserves its
    membership evidence. This is the substitution used by conversions. -/
theorem RelatedSubstitution.leftDiagonal {context : SemanticContext n}
    {s t leftEnv rightEnv : Environment m n}
    (substitution : RelatedSubstitution .standard context s t leftEnv rightEnv) :
    RelatedSubstitution .standard context s s leftEnv leftEnv := by
  refine ⟨substitution.leftReevaluation, substitution.leftReevaluation, ?_⟩
  intro slot
  obtain ⟨_, _, relation, level, left, _, model, member⟩ := substitution.lookup slot
  obtain ⟨diagonal, interpreted⟩ := model.compose model.flip
  have same := model.transitive member (model.symmetric member)
  exact ⟨_, _, diagonal, level, left, left, interpreted,
    (model.holds_iff_shared interpreted (.inl rfl) id).mp same⟩

/-- A comparison in one substitution suffices to transfer membership
    between two replays, using the common type on each side. -/
theorem RelatedValueAt.convert {s t : Environment m n} {actual expected : Value n}
    (value : RelatedValueAt .standard s t actual x y)
    (target : RelatedTypeAt .standard s t expected)
    (comparison : RelatedTypeAt .standard s s actual → RelatedTypeAt .standard s s expected →
      RelatedTypeComparison s actual expected) :
    RelatedValueAt .standard s t expected x y := by
  obtain ⟨_, _, source, _, left, right, sourceModel, member⟩ := value
  obtain ⟨_, _, target, _, expectedLeft, expectedRight, targetModel⟩ := target
  obtain ⟨_, _, _, _, sameSource, sameTarget, model⟩ := comparison
    (RelatedTypeAt.left_diagonal (t := t) ⟨_, _, source, _, left, right, sourceModel⟩)
    (RelatedTypeAt.left_diagonal (t := t) ⟨_, _, target, _, expectedLeft, expectedRight, targetModel⟩)
  cases left.deterministic sameSource
  cases expectedLeft.deterministic sameTarget
  have viaComparison := (InterpretedAt.holds_iff_shared sourceModel model (.inl rfl) id).mp member
  exact ⟨_, _, target, _, expectedLeft, expectedRight, targetModel,
    (InterpretedAt.holds_iff_composable model targetModel id).mp viaComparison⟩

/-- Reflexivity needs the two endpoints compared in a single
    substitution as well as the paired endpoints of the expected type. -/
theorem RelatedEvaluation.same {s t leftEnv rightEnv : Environment m n} {A a b : Value n}
    (expected : RelatedTypeAt .standard s t (.eq A a b))
    (compare : ∀ {L R a' b' c' d'} {carrier : RelatedCandidate L R} {level},
      Value.Reevaluates s A L → Value.Reevaluates t A R →
      Value.Reevaluates s a a' → Value.Reevaluates s b b' →
      InterpretedAt .standard level carrier →
      carrier.holds id a' c' → carrier.holds id b' d' → carrier.holds id a' b') :
    RelatedEvaluation .standard s t leftEnv rightEnv .same (.eq A a b) := by
  obtain ⟨_, _, _, _, lhs, rhs, model⟩ := expected
  cases lhs with
  | eq leftCarrier leftSource leftTarget =>
    cases rhs with
    | eq rightCarrier rightSource rightTarget =>
      cases model with
      | eq carrier initial final =>
        have endpoints := compare leftCarrier rightCarrier leftSource leftTarget carrier initial final
        have crossed := InterpretedAt.transitive carrier endpoints final
        have other := InterpretedAt.transitive carrier (InterpretedAt.symmetric carrier endpoints) initial
        refine ⟨_, _, .same, .same, _, _, _, _, .eq leftCarrier leftSource leftTarget,
          .eq rightCarrier rightSource rightTarget, .eq carrier initial final, ?_⟩
        change EqualityEvidence _ _ _ _ _ _ _ .same .same
        simp only [Value.rename_id]
        exact .same crossed other

theorem RelatedEvaluation.same_of_equal_endpoints {s t leftEnv rightEnv : Environment m n}
    {A a b : Value n} (same : a = b) (expected : RelatedTypeAt .standard s t (.eq A a b)) :
    RelatedEvaluation .standard s t leftEnv rightEnv .same (.eq A a b) := by
  subst b
  apply RelatedEvaluation.same expected
  intro _ _ _ _ _ _ _ _ _ _ initial final model related _
  cases initial.deterministic final
  exact InterpretedAt.transitive model related (InterpretedAt.symmetric model related)

theorem RelatedMotive.universe_of_opened {s : Environment m n} {domain : Value n}
    (closure : Closure.Reevaluates s C C') (ρ : Renaming m k) {a : Value k}
    (opened : AppliesClosure C.weaken domain.freshNeutral (.universe level))
    (applied : AppliesClosure (C'.rename ρ) a result) : result = .universe level := by
  have renamed := closure.reindex id ρ (σ' := s.rename ρ) (Environment.lookup_rename s ρ)
  simp only [Closure.rename_id] at renamed
  have replay := opened.reevaluates applied (.lam (renamed.underExtension a)) (.neutral (.var 0))
  cases replay
  rfl

/-- A synthesizing motive has a dependent function type. After comparing
    its domain with the expected domain, replay the fresh opening to see
    that every related application yields a type at the stated level. -/
theorem RelatedEvaluation.synthesizedMotive {s t leftEnv rightEnv : Environment m n}
    {actual expected : Value n}
    (function : RelatedEvaluation .standard s t leftEnv rightEnv term (.pi actual codomain))
    (target : RelatedTypeAt .standard s t expected)
    (compare : RelatedTypeAt .standard s s actual → RelatedTypeAt .standard s s expected →
      RelatedTypeComparison s actual expected)
    (opened : AppliesClosure codomain.weaken expected.freshNeutral (.universe level)) :
    RelatedEvaluation .standard s t leftEnv rightEnv term (.pi expected (.constant (.universe level))) := by
  obtain ⟨F, G, leftEval, rightEval, _, _, _, _, leftType, rightType, model, functions⟩ := function
  cases leftType with
  | pi leftDomain leftCodomain =>
    cases rightType with
    | pi rightDomain rightCodomain =>
      cases model with
      | pi domainModel fiberModels =>
        rename_i prior family
        obtain ⟨_, _, domain, domainLevel, expectedLeft, expectedRight, domainModel'⟩ := target
        obtain ⟨_, _, _, _, comparedLeft, comparedRight, comparison⟩ := compare
          (RelatedTypeAt.left_diagonal (t := t) ⟨_, _, prior, _, leftDomain, rightDomain, domainModel⟩)
          (RelatedTypeAt.left_diagonal (t := t) ⟨_, _, domain, _, expectedLeft, expectedRight, domainModel'⟩)
        cases leftDomain.deterministic comparedLeft
        cases expectedLeft.deterministic comparedRight
        have interpreted : InterpretedAt .standard (max domainLevel (level + 1))
            (domain.pi (motiveCodomains .standard level domain)) :=
          .pi (InterpretedAt.raise domainModel' (Nat.le_max_left _ _))
            (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        refine ⟨F, G, leftEval, rightEval, _, _, _, _, .pi expectedLeft (.syntax (.extend .empty .universe)),
          .pi expectedRight (.syntax (.extend .empty .universe)), interpreted, ?_⟩
        intro _ ρ _ _ args
        have oldArgs := (InterpretedAt.holds_iff_shared domainModel comparison (.inl rfl) (ρ ∘ id)).mpr
          ((InterpretedAt.holds_iff_composable comparison domainModel' (ρ ∘ id)).mpr args)
        obtain ⟨_, _, left, right, results⟩ := functions ρ oldArgs
        have leftSort := RelatedMotive.universe_of_opened leftCodomain (ρ ∘ id) opened (family.leftApplies oldArgs)
        have rightSort := RelatedMotive.universe_of_opened rightCodomain (ρ ∘ id) opened (family.rightApplies oldArgs)
        have fiberModel := fiberModels oldArgs
        generalize h : family.fiber oldArgs = fiber at results leftSort rightSort fiberModel
        cases fiber
        simp only at leftSort rightSort
        subst_vars
        cases fiberModel with
        | sort below => exact ⟨_, _, left, right, results⟩

end Tartlet.Proofs
