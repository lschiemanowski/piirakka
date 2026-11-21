import Tartlet.Proofs.CapturedTyping
import Tartlet.Proofs.Typing

/-!
# Origins of type-valued motives

A motive can be checked at a function type with constant universe
codomain. For a synthesized motive, replay the opening recorded by
family formation. Every application of the codomain then gives the
same universe, including after substituting for its captured slots.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem StableType.motiveType {context : SemanticContext n} {A : Value n}
    (domain : StableType context A) (level : Nat) :
    StableType context (.pi A (.constant (.universe level))) := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, relation, bound, left, right, model⟩ := domain sub
  exact ⟨_, _, relation.pi (motiveCodomains .standard level relation), max bound (level + 1),
    .pi left (.syntax (.extend .empty .universe)), .pi right (.syntax (.extend .empty .universe)),
    .pi (model.raise (Nat.le_max_left _ _))
      (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))⟩

theorem DiagonalTypeComparison.motiveType {source target : SemanticContext n} {A B : Value n}
    (domains : DiagonalTypeComparison source target A B) (level : Nat) :
    DiagonalTypeComparison source target (.pi A (.constant (.universe level)))
      (.pi B (.constant (.universe level))) := by
  intro _ _ _ _ _ _ sub revised left right
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      cases leftClosure with
      | «syntax» leftCapture =>
        cases rightClosure with
        | «syntax» rightCapture =>
          cases leftCapture with
          | extend leftPrior leftValue =>
            cases rightCapture with
            | extend rightPrior rightValue =>
              cases leftPrior
              cases rightPrior
              cases leftValue
              cases rightValue
              obtain ⟨relation, bound, model⟩ := domains sub revised leftDomain rightDomain
              exact ⟨relation.pi (motiveCodomains .standard level relation), max bound (level + 1),
                .pi (model.raise (Nat.le_max_left _ _))
                  (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))⟩

private theorem reflexiveCheckChild {context : SemanticContext n}
    (typing : Synthesizes context expression term A) (agreement : Conversion.TypesAgree A A)
    (child : TypingDerivation.Child node (.check (.conv typing agreement))) :
    node = .synth typing := by
  cases child with
  | convTerm =>
    rename_i actual _ found
    cases (typing.deterministic found).2
    rfl
  | lambdaBody => cases typing
  | pairHead => cases typing
  | pairTail => cases typing
  | successor => cases typing

private theorem LocalComparisons.reflexiveCheck {context : SemanticContext n}
    (typing : Synthesizes context expression term A) (agreement : Conversion.TypesAgree A A)
    (known : LocalComparisons (.synth typing)) :
    LocalComparisons (.check (.conv typing agreement)) where
  check := by
    intro _ _ _ _ _ _ _ _ _ _ _ checked agree site sub left right
    cases site with
    | root => exact RelatedTypeComparison.of_eq (checked.deterministic typing).2 left
    | within edge path =>
      cases reflexiveCheckChild typing agreement edge
      exact known.check (typed := checked) (agrees := agree) path sub left right
  motive := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ inferred agree opened evaluated site sub left right
    cases site with
    | within edge path =>
      cases reflexiveCheckChild typing agreement edge
      exact known.motive (typed := inferred) (agrees := agree) (opened := opened)
        (evaluated := evaluated) path sub left right
  endpoints := by
    intro _ _ _ _ _ _ _ _ _ _ agree site sub
    cases site with
    | root => cases typing
    | within edge path =>
      cases reflexiveCheckChild typing agreement edge
      exact known.endpoints (agrees := agree) path sub

private theorem LocalComparisons.motiveCast {source : SemanticContext n}
    {typing : Synthesizes source expression term (.pi actual codomain)}
    {agrees : Conversion.TypesAgree actual expected}
    {opened : AppliesClosure codomain.weaken expected.freshNeutral (.universe level)}
    {evaluated : Evaluates source.values term value}
    (known : LocalComparisons (.motive (.synth typing agrees opened evaluated)))
    (function : StableType source (.pi actual codomain)) (domain : StableType source expected) :
    DiagonalTypeComparison source source (.pi actual codomain) (.pi expected (.constant (.universe level))) := by
  intro _ _ _ _ _ _ sub revised left right
  obtain ⟨_, _, _, _, actualType, _actualRight, interpreted⟩ := function sub
  have actualDomain : RelatedTypeAt .standard _ _ actual := (function sub).piDomain
  have expectedDomain := domain revised
  cases left.deterministic actualType
  cases left with
  | pi leftDomain leftClosure =>
    cases right with
    | pi rightDomain rightClosure =>
      obtain ⟨_, _, jointDomain, bound, leftType, rightType, model⟩ :=
        known.motive (typed := typing) (agrees := agrees) (opened := opened) (evaluated := evaluated)
          .root sub actualDomain expectedDomain
      cases leftDomain.deterministic leftType
      cases rightDomain.deterministic rightType
      cases rightClosure with
      | «syntax» saved =>
        cases saved with
        | extend prior universeValue =>
          cases prior
          cases universeValue
          cases interpreted with
          | pi oldDomain _fibers =>
            rename_i oldFamily
            let families : RelatedClosureFamily jointDomain _ (.constant (.universe level)) :=
              { fiber := fun _ => ⟨.universe level, .universe level, (universeCodeAt .standard level).relation⟩
                leftApplies := fun {m ρ a b} args => by
                  have oldArgs := (InterpretedAt.holds_iff_shared oldDomain model (.inl rfl) ρ).mpr args
                  have applied := oldFamily.leftApplies oldArgs
                  have result := RelatedMotive.universe_of_opened leftClosure ρ opened applied
                  simpa only [result] using applied
                rightApplies := fun _ => .beta (.var 1) }
            exact ⟨jointDomain.pi families, max bound (level + 1), .pi (model.raise (Nat.le_max_left _ _))
              (fun _ => .sort (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))⟩

/-- A formed motive retains its origin at the function type used by its
    eliminator, even when its source type was a synthesizing Pi. -/
theorem StableCapture.motiveOrigin {source : SemanticContext slots} {context : SemanticContext n}
    {env : Environment n slots}
    (capture : StableCapture source context env)
    (fixed : Environment.Reevaluates context.values env env)
    (saved : OriginEnvironment (RuntimeOrigin context) source env)
    (formed : FormsFamily source expression A term F level)
    (known : LocalComparisons (.motive formed))
    (domain : StableType source A) (replay : Value.Reevaluates env A D)
    (run : Evaluates env term value) (computed : ContextComputation context)
    (origin : ∀ {type}, SynthesizedInCapture context env term value type → RuntimeOrigin context type value) :
    RuntimeOrigin context (.pi D (.constant (.universe level))) value := by
  cases formed with
  | lam body =>
    have bodyKnown := known.forChild (.lambdaMotiveBody (B := body))
    cases run with
    | lam =>
      cases body with
      | type typed evaluated =>
        let agreement := Conversion.TypesAgree.refl (ReadsType.universe (n := slots + 1) level)
        have synthKnown := bodyKnown.forChild (.formedType (s := typed) (ev := evaluated))
        exact .lambda (.checked capture fixed saved (StableType.motiveType domain level)
          (.pi replay (.syntax (.extend .empty .universe))) (.beta (.var 1)) (.conv typed agreement)
          (LocalComparisons.reflexiveCheck typed agreement synthKnown))
  | synth typing agrees opened evaluated =>
    have synthKnown := known.forChild (.synthMotiveTerm (t := typing) (eqv := agrees)
      (opened := opened) (ev := evaluated))
    have actualStable : StableType _ _ := typing.stableTypeOfComparisons synthKnown
    have expectedStable : StableType _ _ := StableType.motiveType domain level
    obtain ⟨_, _, _, _, _, _, _, _, actualType, _, _, _⟩ :=
      typing.relatedEvaluation synthKnown (capture.atIdentity computed fixed)
    have expectedType : Value.Reevaluates env (.pi A (.constant (.universe level)))
        (.pi D (.constant (.universe level))) := .pi replay (.syntax (.extend .empty .universe))
    have cast : DiagonalTypeComparison context context _ (.pi D (.constant (.universe level))) :=
      capture.compareTypes actualStable expectedStable
        (LocalComparisons.motiveCast (typing := typing) (agrees := agrees) (opened := opened)
          (evaluated := evaluated) known actualStable domain) actualType expectedType
    exact .converted (origin (.synthesized capture fixed saved typing synthKnown actualType run))
      (capture.interpretType actualStable actualType) (capture.interpretType expectedStable expectedType) cast

end Tartlet.Proofs
