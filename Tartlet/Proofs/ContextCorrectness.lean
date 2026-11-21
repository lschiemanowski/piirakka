import Tartlet.Proofs.ContextRepresentation
import Tartlet.Proofs.QuotationCorrectness

/-!
# Normalization in well-formed contexts

A tracked representative preserves the elaborated term and the exact
read-back in both directions. Transfer the verified computation back
to the original context to obtain a result for the executable checker.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics Tartlet.Implementation

theorem ReindexedContexts.synthesize {source target : SemanticContext n}
    (contexts : ReindexedContexts source target id) (typed : Synthesizes source expression term type) :
    ∃ revised, Synthesizes target expression term revised ∧ ReindexedValue n type revised := by
  simpa only [Syntax.rename_id, Value.rename_id] using typed.reindexLexical contexts

theorem ReindexedContexts.check {source target : SemanticContext n} {A B : Value n}
    (contexts : ReindexedContexts source target id) (typed : Checks source expression A term)
    (types : ReindexedValue n A B) : Checks target expression B term := by
  simpa only [Syntax.rename_id] using
    typed.reindexLexical contexts (by simpa only [Value.rename_id] using types)

theorem ReindexedContexts.eval {source target : SemanticContext n}
    (contexts : ReindexedContexts source target id) (evaluated : Evaluates source.values term value) :
    ∃ revised, Evaluates target.values term revised ∧ ReindexedValue n value revised := by
  simpa only [Syntax.rename_id, Value.rename_id] using contexts.evaluate evaluated

theorem ReindexedContexts.formType {source target : SemanticContext n}
    (contexts : ReindexedContexts source target id) (formed : FormsType source expression term type level) :
    ∃ revised, FormsType target expression term revised level ∧ ReindexedValue n type revised := by
  simpa only [Syntax.rename_id, Value.rename_id] using formed.reindexLexical contexts

theorem ReindexedContexts.formFamily {source target : SemanticContext n} {A B : Value n}
    (contexts : ReindexedContexts source target id) (formed : FormsFamily source expression A term motive level)
    (types : ReindexedValue n A B) :
    ∃ revised, FormsFamily target expression B term revised level ∧ ReindexedValue n motive revised := by
  simpa only [Syntax.rename_id, Value.rename_id] using
    formed.reindexLexical contexts (by simpa only [Value.rename_id] using types)

theorem ReindexedContexts.bindAtId {source target : SemanticContext n} {A B : Value n}
    (contexts : ReindexedContexts source target id) (types : ReindexedValue n A B) :
    ReindexedContexts (source.bind A) (target.bind B) id := by
  simpa only [Renaming.lift_id] using contexts.bind (by simpa only [Value.rename_id] using types)

theorem ReindexedContexts.defineAtId {source target : SemanticContext n} {A B a b : Value n}
    (contexts : ReindexedContexts source target id) (types : ReindexedValue n A B) (values : ReindexedValue n a b) :
    ReindexedContexts (source.define A a) (target.define B b) id := by
  simpa only [Renaming.lift_id] using
    contexts.define (by simpa only [Value.rename_id] using types) (by simpa only [Value.rename_id] using values)

theorem _root_.Tartlet.Semantics.NormalizesExpr.inCorrespondingContext {source target : SemanticContext n}
    (normalized : NormalizesExpr source expression output) (contexts : ReindexedContexts source target id) :
    NormalizesExpr target expression output := by
  cases normalized with
  | annotated typing evaluated annotation body =>
    obtain ⟨_, typed, types⟩ := contexts.synthesize typing
    obtain ⟨_, run, values⟩ := contexts.eval evaluated
    exact .annotated typed run (annotation.reindexLexical types) (body.reindexLexical types values)

theorem normalizationTotal : NormalizationTotal := by
  intro _ _ _ _ _ wellFormed typed
  obtain ⟨_, contexts, tracked⟩ := wellFormed.represented
  obtain ⟨_, revised, _⟩ := contexts.synthesize typed
  obtain ⟨output, returned⟩ := tracked.normalizes revised
  exact ⟨output, normalize_complete ((normalize_sound returned).inCorrespondingContext contexts.symm)⟩

theorem normalizationCorrect : NormalizationCorrect where
  specification := normalizationSpecification
  total := normalizationTotal
  rechecks := by
    intro _ _ _ _ _ _ wellFormed typed returned
    obtain ⟨_, contexts, tracked⟩ := wellFormed.represented
    obtain ⟨_, original, layout⟩ := contexts.synthesize typed
    have normalized := normalize_complete ((normalize_sound returned).inCorrespondingContext contexts)
    obtain ⟨⟨_, _, revised, agrees⟩, _⟩ := tracked.normalizationResubmits original normalized
    obtain ⟨_, checked, other⟩ := contexts.symm.synthesize revised
    exact ⟨_, _, checked, agrees.reindexLexical layout.symm other⟩
  roundTrip := by
    intro _ _ _ _ wellFormed returned
    obtain ⟨_, contexts, tracked⟩ := wellFormed.represented
    have normalized := normalize_complete ((normalize_sound returned).inCorrespondingContext contexts)
    obtain ⟨again, resubmitted, agrees⟩ := tracked.normalizationRoundTrip normalized
    exact ⟨again, normalize_complete ((normalize_sound resubmitted).inCorrespondingContext contexts.symm), agrees⟩

theorem synthesisPreservation : SynthesisPreservation := by
  intro _ _ _ _ _ _ wellFormed typed evaluated
  obtain ⟨_, contexts, tracked⟩ := wellFormed.represented
  obtain ⟨_, synthesis, types⟩ := contexts.synthesize typed
  obtain ⟨_, run, values⟩ := contexts.eval evaluated
  obtain ⟨normal, elaborated, read, checked⟩ := tracked.synthesisPreservation synthesis run
  exact ⟨normal, elaborated, read.reindexLexical types.symm values.symm, contexts.symm.check checked types.symm⟩

end Tartlet.Proofs
