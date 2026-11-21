import Tartlet.Proofs.ContextTermination

/-!
# Checker termination on tracked inputs

A tracked context can serve as its own representative. The wrappers
apply the termination proof with the identity correspondence.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

theorem TrackedContext.synthFinishes (context : SemanticContext n) (expression : Expr n)
    (tracked : TrackedContext context) : (synth context expression).Finishes :=
  ReindexedContexts.synthFinishes context context expression (ReindexedContexts.refl context) tracked

theorem TrackedContext.checkFinishes (context : SemanticContext n) (expression : Expr n) (expected : Value n)
    (tracked : TrackedContext context) (type : TrackedType context expected)
    (support : expected.Supported context.Reflected) : (check context expression expected).Finishes :=
  ReindexedContexts.checkFinishes context context expression expected expected (ReindexedContexts.refl context) tracked
    (ReindexedValue.refl expected) type support

theorem TrackedContext.formTypeFinishes (context : SemanticContext n) (expression : Expr n)
    (tracked : TrackedContext context) : (formType context expression).Finishes :=
  ReindexedContexts.formTypeFinishes context context expression (ReindexedContexts.refl context) tracked

theorem TrackedContext.formFamilyFinishes (context : SemanticContext n) (expression : Expr n) (domain : Value n)
    (tracked : TrackedContext context) (type : TrackedType context domain)
    (support : domain.Supported context.Reflected) : (formFamily context expression domain).Finishes :=
  ReindexedContexts.formFamilyFinishes context context expression domain domain (ReindexedContexts.refl context) tracked
    (ReindexedValue.refl domain) type support

theorem TrackedContext.normalizeFinishes {context : SemanticContext n} (tracked : TrackedContext context)
    (expression : Expr n) : (normalize context expression).Finishes := by
  unfold normalize
  refine bind_finishes (TrackedContext.synthFinishes context expression tracked) ?_
  rintro ⟨term, type⟩ returned
  have typing := synth_sound returned
  have inferred := ((TypingDerivation.synth typing).verified tracked).output
  obtain ⟨_, evaluated, value⟩ := tracked.evalSynth typing
  obtain ⟨_, typeRead⟩ := inferred.readsType tracked.computed
  obtain ⟨_, valueRead⟩ := value.readsTerm tracked.computed
  rw [Computation.bind_of_returns (eval_complete evaluated), Computation.bind_of_returns (readType_complete typeRead),
    Computation.bind_of_returns (readTerm_complete valueRead)]
  exact pure_finishes _

theorem checkFinishesInEmpty (expression : Expr 0) {expected : Value 0}
    (valid : ValidType .empty expected) : (check .empty expression expected).Finishes :=
  TrackedContext.checkFinishes .empty expression expected TrackedContext.empty
    valid.trackedClosed (valid.supported trivial)

theorem formFamilyFinishesInEmpty (expression : Expr 0) {domain : Value 0}
    (valid : ValidType .empty domain) : (formFamily .empty expression domain).Finishes :=
  TrackedContext.formFamilyFinishes .empty expression domain TrackedContext.empty
    valid.trackedClosed (valid.supported trivial)

/-- The checker termination contract follows once well-formed contexts
    and valid supplied types carry their tracking evidence. -/
theorem checkerTermination_of_tracking
    (tracking : ∀ {n} {context : SemanticContext n}, context.WellFormed → TrackedContext context)
    (types : ∀ {n} {context : SemanticContext n} {A : Value n},
      context.WellFormed → ValidType context A → TrackedType context A) :
    CheckerTermination where
  synthesis := fun expression wf => TrackedContext.synthFinishes _ expression (tracking wf)
  checking := by
    intro _ context expression expected wf valid
    exact TrackedContext.checkFinishes context expression expected (tracking wf) (types wf valid)
      (valid.supported (tracking wf).valueSupport)
  typeFormation := fun expression wf => TrackedContext.formTypeFinishes _ expression (tracking wf)
  familyFormation := by
    intro _ context expression domain wf valid
    exact TrackedContext.formFamilyFinishes context expression domain (tracking wf) (types wf valid)
      (valid.supported (tracking wf).valueSupport)

end Tartlet.Proofs
