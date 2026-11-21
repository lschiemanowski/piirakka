import Tartlet.Proofs.LexicalTyping
import Tartlet.Proofs.ScopeInjectivity
import Tartlet.Proofs.VerifiedOperations

/-!
# Checked values carried into an extended scope

Evaluation of a weakened value keeps the original lexical environment
of its closures. The conversion case can track the synthesized value
before weakening. Pair introduction computes the second component's
type using the weakened first component.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive TrackedExtension :
    {n m : Nat} → SemanticContext n → SemanticContext m → Renaming n m → Prop where
  | refl (tracked : TrackedContext context) : TrackedExtension context context id
  | extend {source : SemanticContext n} {prior : SemanticContext m} {target : SemanticContext (m + 1)}
      {rename : Renaming n m} {A : Value m} {value : Value (m + 1)}
      (earlier : TrackedExtension source prior rename)
      (types : target.types = prior.types.weaken.extend A.weaken)
      (values : target.values = prior.values.weaken.extend value)
      (tracked : TrackedContext target) : TrackedExtension source target (Fin.succ ∘ rename)

namespace TrackedExtension

theorem sourceTracked (path : TrackedExtension source target rename) : TrackedContext source := by
  induction path with
  | refl tracked => exact tracked
  | extend _ _ _ _ earlier => exact earlier

theorem targetTracked (path : TrackedExtension source target rename) : TrackedContext target := by
  cases path with
  | refl tracked | extend _ _ _ tracked => exact tracked

theorem scope_le {source : SemanticContext n} {target : SemanticContext m}
    (path : TrackedExtension source target rename) : n ≤ m := by
  induction path with
  | refl => exact Nat.le_refl _
  | extend _ _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)

theorem injective {source : SemanticContext n} {target : SemanticContext m}
    (path : TrackedExtension source target rename) : Function.Injective rename := by
  induction path with
  | refl => exact fun _ _ same => same
  | extend _ _ _ _ earlier => exact fun _ _ same => earlier (Fin.succ_inj.mp same)

theorem sourceWellFormed (path : TrackedExtension source target rename)
    (wellFormed : target.WellFormed) : source.WellFormed := by
  induction path with
  | refl => exact wellFormed
  | extend _ types values _ earlier => exact earlier (wellFormed.beforeExtension types values)

theorem compose (first : TrackedExtension source middle ρ)
    (second : TrackedExtension middle target σ) : TrackedExtension source target (σ ∘ ρ) := by
  induction second with
  | refl => simpa only [Function.id_comp] using first
  | extend _ types values tracked earlier => exact .extend (earlier first) types values tracked

theorem reflected {source : SemanticContext n} {target : SemanticContext m} {rename : Renaming n m}
    (path : TrackedExtension source target rename) (slot : Fin n)
    (allowed : source.Reflected slot) : target.Reflected (rename slot) := by
  induction path with
  | refl => exact allowed
  | extend _ _ values _ earlier => exact SemanticContext.Reflected.extendScope values (earlier allowed)

theorem tracksType {source : SemanticContext n} {A : Value n}
    (path : TrackedExtension source target rename) (type : TrackedType source A) :
    TrackedType target (A.rename rename) := by
  induction path with
  | refl => simpa only [Value.rename_id] using type
  | extend prior types values _ earlier =>
    simpa only [Value.weaken, Value.rename_comp] using
      (earlier type).weakenAcross prior.targetTracked.computed types values

theorem tracksOperand {source : SemanticContext n} {A a : Value n}
    (path : TrackedExtension source target rename) (value : TrackedOperand source A a) :
    TrackedOperand target (A.rename rename) (a.rename rename) := by
  induction path with
  | refl => simpa only [Value.rename_id] using value
  | extend prior types values _ earlier =>
    simpa only [Value.weaken, Value.rename_comp] using
      (earlier value).weakenAcross prior.targetTracked.computed types values

theorem reindexedContexts (path : TrackedExtension source target rename) : ReindexedContexts source target rename := by
  induction path with
  | refl => exact ReindexedContexts.refl _
  | extend _ types values _ earlier =>
    constructor
    · intro slot
      simpa only [types, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp] using (earlier.types slot).rename Fin.succ
    · intro slot
      simpa only [values, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
        Environment.lookup_rename, Value.rename_comp] using (earlier.values slot).rename Fin.succ

theorem replaysCapture {source : SemanticContext n} {target : SemanticContext m}
    (path : TrackedExtension source target rename) :
    Environment.Reevaluates target.values (source.values.rename rename) (source.values.rename rename) := by
  induction path with
  | refl tracked => simpa only [Environment.rename_id] using tracked.computed.leftReevaluation
  | extend _ _ values _ earlier =>
    rw [values, ← Environment.rename_comp]
    exact earlier.extendScope _

end TrackedExtension

private theorem StableOperand.pair {context : SemanticContext n} {A a B b : Value n}
    (expected : StableType context (.sigma A C))
    (first : StableOperand context A a) (last : StableOperand context B b)
    (opened : AppliesClosure C a B) : StableOperand context (.sigma A C) (.pair a b) := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, _, _, leftType, rightType, model⟩ := expected sub
  obtain ⟨_, _, firstL, firstR, heads⟩ := first sub
  obtain ⟨_, _, lastL, lastR, tails⟩ := last sub
  cases leftType with
  | sigma domainL closureL =>
    cases rightType with
    | sigma domainR closureR =>
      cases model with
      | sigma domainModel fiberModels =>
        rename_i domain family
        have firsts := heads.member domainL domainR domainModel
        have openedL := family.leftApplies firsts
        have openedR := family.rightApplies firsts
        rw [Closure.rename_id] at openedL openedR
        have fiber := fiberModels firsts
        have seconds := tails.member (opened.reevaluates openedL (.lam closureL) firstL)
          (opened.reevaluates openedR (.lam closureR) firstR) fiber
        refine ⟨_, _, .pair firstL lastL, .pair firstR lastR, _, _, domain.sigma family, _,
          .sigma domainL closureL, .sigma domainR closureR, .sigma domainModel fiberModels, ?_⟩
        intro k ρ
        have renamed := domain.relatedAfterRename ρ firsts
        let original := family.fiber firsts
        let revised : RelatedFiber k :=
          ⟨original.left.rename ρ, original.right.rename ρ, original.relation.reindex ρ⟩
        have sameFiber : revised = family.fiber renamed :=
          RelatedFiber.eq_of_interpreted
            ((openedL.rename ρ).deterministic (family.leftApplies renamed))
            ((openedR.rename ρ).deterministic (family.rightApplies renamed))
            (fiber.reindex ρ) (fiberModels renamed)
        refine ⟨_, _, .pair, .pair, renamed, _, _, .pair, .pair, ?_⟩
        rw [← sameFiber]
        exact original.relation.relatedAfterRename ρ seconds

private theorem TrackedOperand.pairIntro {context : SemanticContext n} {A a B b : Value n}
    (expected : TrackedType context (.sigma A C))
    (first : TrackedOperand context A a) (last : TrackedOperand context B b)
    (opened : AppliesClosure C a B) : TrackedOperand context (.sigma A C) (.pair a b) :=
  ⟨StableOperand.pair expected.stable first.stable last.stable opened,
    .pair expected.stable opened first.origin last.origin, expected.replay, .pair first.valueReplay last.valueReplay⟩

private theorem Conversion.ValuesAgree.rename {A a b : Value n} (agreement : Conversion.ValuesAgree A a b)
    (ρ : Renaming n m) : Conversion.ValuesAgree (A.rename ρ) (a.rename ρ) (b.rename ρ) := by
  obtain ⟨_, _, left, right, same⟩ := agreement
  exact ⟨_, _, left.rename ρ, right.rename ρ, same.rename ρ⟩

private theorem TrackedContext.trackLiteral {context : SemanticContext n} {A a : Value n}
    (tracked : TrackedContext context) (expected : TrackedType context A) (support : A.Supported context.Reflected)
    (typing : Checks context expression A term) (run : Evaluates context.values term a) :
    TrackedOperand context A a :=
  tracked.trackCheck typing ((TypingDerivation.check typing).verified ⟨tracked, expected, support⟩).comparisons expected run

theorem _root_.Tartlet.Semantics.Checks.weakenedOperand {source : SemanticContext n}
    {target : SemanticContext m} {A a : Value n} {rename : Renaming n m}
    (typing : Checks source expression A term) (evaluated : Evaluates source.values term a)
    (extension : TrackedExtension source target rename)
    (expected : TrackedType target (A.rename rename)) (support : (A.rename rename).Supported target.Reflected)
    (lambda : ∀ {D : Value n} {C : Closure n} {bodyExpr : Expr (n + 1)} {body : Term (n + 1)}
      {B : Value (n + 1)}, n < m → AppliesClosure C.weaken D.freshNeutral B →
      Checks (source.bind D) bodyExpr B body →
      TrackedType target ((Value.pi D C).rename rename) → ((Value.pi D C).rename rename).Supported target.Reflected →
      TrackedOperand target ((Value.pi D C).rename rename) (.lam (.syntax (source.values.rename rename) body))) :
    TrackedOperand target (A.rename rename) (a.rename rename) :=
  match typing with
  | .conv synthesized agrees => by
    have prior := extension.sourceTracked
    let verified := (TypingDerivation.synth synthesized).verified prior
    have inferred := extension.tracksType verified.output
    have operand := extension.tracksOperand (prior.trackSynthesis synthesized verified.comparisons evaluated)
    exact operand.convert expected.stable expected.replay
      (TrackedType.compare extension.targetTracked.computed inferred expected (agrees.rename rename))
  | .lam opened body => by
    cases evaluated
    cases extension with
    | refl tracked =>
      simp only [Value.rename_id] at expected support ⊢
      exact tracked.trackLiteral expected support (.lam opened body) (.lam _)
    | extend prior _ _ _ =>
      exact lambda (Nat.lt_succ_of_le prior.scope_le) opened body expected support
  | .cons first firstRun opened last => by
    cases evaluated with
    | cons evaluatedFirst evaluatedLast =>
      cases firstRun.deterministic evaluatedFirst
      obtain ⟨_, domain, family, closureReplay⟩ := expected.sigmaParts
      have head := first.weakenedOperand evaluatedFirst extension domain support.1 lambda
      have fiber := opened.rename rename
      have tailType := family.apply closureReplay head extension.targetTracked.computed fiber
      have headSupport := (evaluatedFirst.supported extension.sourceTracked.valueSupport).rename rename extension.reflected
      have tail := last.weakenedOperand evaluatedLast extension tailType
        (fiber.supported support.2 headSupport) lambda
      exact TrackedOperand.pairIntro expected head tail fiber
  | .zero => by cases evaluated; exact TrackedOperand.zero
  | .add1 predecessor => by
    cases evaluated with
    | add1 evaluated =>
      exact (predecessor.weakenedOperand evaluated extension expected support lambda).successor
  | .sole => by cases evaluated; exact extension.targetTracked.trackLiteral expected support .sole .sole
  | .quote symbol => by cases evaluated; exact extension.targetTracked.trackLiteral expected support (.quote symbol) (.quote symbol)
  | .same agrees => by
    cases evaluated
    exact extension.targetTracked.trackLiteral expected support (.same (Conversion.ValuesAgree.rename agrees rename)) .same
termination_by structural typing

/-- A checked operand can be represented in the longer lexical context
    by renaming its elaboration. The representation has the exact
    weakened type and evaluates with a corresponding closure layout. -/
theorem _root_.Tartlet.Semantics.Checks.weakenedRepresentation {source : SemanticContext n}
    {target : SemanticContext m} {A a : Value n} {rename : Renaming n m}
    (typing : Checks source expression A term) (evaluated : Evaluates source.values term a)
    (extension : TrackedExtension source target rename)
    (expected : TrackedType target (A.rename rename)) (support : (A.rename rename).Supported target.Reflected) :
    ∃ padded, TrackedOperand target (A.rename rename) padded ∧ ReindexedValue m (a.rename rename) padded := by
  have contexts := extension.reindexedContexts
  have typed := typing.reindexLexical contexts (ReindexedValue.refl _)
  obtain ⟨padded, evaluated, layouts⟩ := contexts.evaluate evaluated
  exact ⟨padded, extension.targetTracked.trackLiteral expected support typed evaluated, layouts⟩

theorem _root_.Tartlet.Semantics.Checks.weakenedReadBack {source : SemanticContext n}
    {target : SemanticContext m} {A a : Value n} {rename : Renaming n m}
    (typing : Checks source expression A term) (evaluated : Evaluates source.values term a)
    (extension : TrackedExtension source target rename)
    (expected : TrackedType target (A.rename rename)) (support : (A.rename rename).Supported target.Reflected) :
    ∃ normal, ReadsTerm (A.rename rename) (a.rename rename) normal := by
  obtain ⟨_, represented, layouts⟩ := typing.weakenedRepresentation evaluated extension expected support
  obtain ⟨normal, read⟩ := represented.readsTerm extension.targetTracked.computed
  exact ⟨normal, read.reindexLexical (ReindexedValue.refl _) layouts.symm⟩

end Tartlet.Proofs
