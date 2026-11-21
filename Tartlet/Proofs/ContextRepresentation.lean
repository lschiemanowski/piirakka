import Tartlet.Proofs.InstantiationTracking

/-!
# Tracked representatives of semantic contexts

A semantic closure can have fewer saved slots than its elaboration
would capture in the current context. We keep the exact semantic
context and use a tracked representative whose corresponding closures
may use different lexical layouts.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem Evaluates.inRelatedSlots {env other : Environment n slots} {term : Term slots}
    (run : Evaluates env term value) (related : ReindexedSlots env other id id) :
    ∃ revised, Evaluates other term revised ∧ ReindexedValue n value revised := by
  simpa only [Syntax.rename_id] using run.reindexLexical related term.rename_id.symm

private theorem ReindexedSlots.extendPair {env other : Environment n slots}
    (related : ReindexedSlots env other id id) (argument : ReindexedValue n a b) :
    ReindexedSlots (env.extend a) (other.extend b) id id := by
  simpa only [Renaming.lift_id] using related.bind argument

private theorem TrackedOperand.retargetLayout {target : SemanticContext n} {A B C a : Value n}
    (operand : TrackedOperand target B a) (inferred : TrackedType target B) (expected : TrackedType target C)
    (first : ReindexedValue n A B) (second : ReindexedValue n A C)
    (computed : ContextComputation target) : TrackedOperand target C a := by
  obtain ⟨normal, read⟩ := inferred.readsType computed
  have other := (read.reindexLexical first.symm).reindexLexical second
  have agrees : Conversion.TypesAgree B C := ⟨normal, normal, read, other, NormalEq.refl normal⟩
  exact operand.convert expected.stable expected.replay (TrackedType.compare computed inferred expected agrees)

mutual
  theorem _root_.Tartlet.Semantics.Denotes.represented {source : SemanticContext n} {target : SemanticContext m}
      {A a : Value n} {B : Value m} (denotes : Denotes source A a)
      (contexts : ReindexedContexts source target ρ) (tracked : TrackedContext target)
      (types : ReindexedValue m (A.rename ρ) B) (expected : TrackedType target B)
      (support : B.Supported target.Reflected) :
      ∃ b, ReindexedValue m (a.rename ρ) b ∧ TrackedOperand target B b ∧ b.Supported target.Reflected :=
    match n, source, A, a, denotes with
    | _, _, _, _, .checked typing evaluated => by
      have checked := typing.reindexLexical contexts types
      have verified := (TypingDerivation.check checked).verified ⟨tracked, expected, support⟩
      obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
      exact ⟨_, values, tracked.trackCheck checked verified.comparisons expected run,
        run.supported tracked.valueSupport⟩
    | _, _, _, _, .synthesized typing evaluated => by
      obtain ⟨_, synthesis, inferred⟩ := typing.reindexLexical contexts
      have verified := (TypingDerivation.synth synthesis).verified tracked
      obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
      have operand := tracked.trackSynthesis synthesis verified.comparisons run
      exact ⟨_, values, operand.retargetLayout verified.output expected inferred types tracked.computed,
        run.supported tracked.valueSupport⟩
    | _, _, _, _, .instantiated lexicalWF instantiated formed checked typeEval evaluated => by
      obtain ⟨_, layout, saved, envSupport⟩ := instantiated.represented lexicalWF contexts tracked
      obtain ⟨_, rawType, inferred⟩ := Evaluates.inRelatedSlots (typeEval.rename ρ) layout
      obtain ⟨_, run, values⟩ := Evaluates.inRelatedSlots (evaluated.rename ρ) layout
      have lexical := lexicalWF.tracked
      have code := (TypingDerivation.formation formed).verified lexical
      have verified := (TypingDerivation.check checked).verified
        ⟨lexical, code.output.asType, formed.evaluates.supported lexical.valueSupport⟩
      have type := (saved.trackFormation tracked.computed formed code.comparisons rawType).asType
      have operand := saved.trackChecked tracked.computed formed code.comparisons rawType
        checked verified.comparisons run
      exact ⟨_, values, operand.retargetLayout type expected inferred types tracked.computed, run.supported envSupport⟩
    | _, _, _, _, .weakenBind _ prior | _, _, _, _, .weakenDefine _ _ prior => by
      have result := prior.represented (contexts.beforeExtension rfl rfl) tracked
        (by simpa only [Value.weaken, Value.rename_comp] using types) expected support
      simpa only [Value.weaken, Value.rename_comp] using result
  termination_by structural denotes

  theorem _root_.Tartlet.Semantics.Instantiates.represented {source : SemanticContext n}
      {target : SemanticContext m} {lexical : SemanticContext slots} {env : Environment n slots}
      (instantiated : Instantiates source telescope env) (lexicalWF : Context.WellFormed telescope lexical)
      (contexts : ReindexedContexts source target ρ) (tracked : TrackedContext target) :
      ∃ revised, ReindexedSlots (env.rename ρ) revised id id ∧ TrackedInstantiation lexical target revised ∧
        revised.Supported target.Reflected :=
    match instantiated, lexicalWF with
    | .empty, .empty => ⟨.empty, ReindexedSlots.refl .empty, ⟨.empty, .empty, OriginEnvironment.empty⟩, trivial⟩
    | .bind prior typeEval argument, .bind formedPrior formed => by
      obtain ⟨_, layout, saved, envSupport⟩ := prior.represented formedPrior contexts tracked
      obtain ⟨_, domainEval, domain⟩ := Evaluates.inRelatedSlots (typeEval.rename ρ) layout
      have localContext := formedPrior.tracked
      have code := (TypingDerivation.formation formed).verified localContext
      have expected := (saved.trackFormation tracked.computed formed code.comparisons domainEval).asType
      obtain ⟨value, layouts, operand, support⟩ :=
        argument.represented contexts tracked domain expected (domainEval.supported envSupport)
      exact ⟨_, layout.extendPair layouts, saved.extendBinding localContext tracked formed domainEval (fun _ => operand),
        envSupport, support⟩
    | .define prior evaluated, .define formedPrior formed checked original => by
      obtain ⟨_, layout, saved, envSupport⟩ := prior.represented formedPrior contexts tracked
      obtain ⟨_, run, values⟩ := Evaluates.inRelatedSlots (evaluated.rename ρ) layout
      exact ⟨_, layout.extendPair values,
        saved.extendDefinition formedPrior.tracked tracked formed checked original run, envSupport, run.supported envSupport⟩
  termination_by structural instantiated
end

theorem _root_.Tartlet.Semantics.ValidType.represented {source : SemanticContext n} {target : SemanticContext m}
    {A : Value n} (valid : ValidType source A) (contexts : ReindexedContexts source target ρ)
    (tracked : TrackedContext target) :
    ∃ B, ReindexedValue m (A.rename ρ) B ∧ TrackedType target B ∧ B.Supported target.Reflected :=
  match n, source, A, valid with
  | _, _, _, .formed formed => by
    obtain ⟨_, revised, related⟩ := formed.reindexLexical contexts
    have verified := (TypingDerivation.formation revised).verified tracked
    exact ⟨_, related, verified.output.asType, revised.evaluates.supported tracked.valueSupport⟩
  | _, _, _, .instantiated lexicalWF instantiated formed evaluated => by
    obtain ⟨_, layout, saved, envSupport⟩ := instantiated.represented lexicalWF contexts tracked
    obtain ⟨_, run, layouts⟩ := Evaluates.inRelatedSlots (evaluated.rename ρ) layout
    have code := (TypingDerivation.formation formed).verified lexicalWF.tracked
    exact ⟨_, layouts, (saved.trackFormation tracked.computed formed code.comparisons run).asType,
      run.supported envSupport⟩
  | _, _, _, .weakenBind _ prior | _, _, _, .weakenDefine _ _ prior => by
    simpa only [Value.weaken, Value.rename_comp] using prior.represented (contexts.beforeExtension rfl rfl) tracked
termination_by structural valid

/-- A tracked representative uses the same ambient indices as the
    original. Its lexical layouts are allowed to differ. -/
def ContextRepresentation (context : SemanticContext n) : Prop :=
  ∃ representative : SemanticContext n, ReindexedContexts context representative id ∧ TrackedContext representative

theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.represented {context : SemanticContext n}
    (wellFormed : context.WellFormed) : ContextRepresentation context := by
  induction wellFormed with
  | empty =>
    exact ⟨.empty, ⟨fun slot => Fin.elim0 slot, fun slot => Fin.elim0 slot⟩, TrackedContext.empty⟩
  | bind _ valid earlier =>
    obtain ⟨_, contexts, tracked⟩ := earlier
    obtain ⟨_, types, expected, support⟩ := valid.represented contexts tracked
    exact ⟨_, by simpa only [Renaming.lift_id] using contexts.bind types, tracked.bind expected support⟩
  | defineChecked _ formed typed evaluated earlier =>
    obtain ⟨_, contexts, tracked⟩ := earlier
    obtain ⟨_, declaration, types⟩ := formed.reindexLexical contexts
    have expected := ((TypingDerivation.formation declaration).verified tracked).output.asType
    have support := declaration.evaluates.supported tracked.valueSupport
    have checked := typed.reindexLexical contexts types
    have verified := (TypingDerivation.check checked).verified ⟨tracked, expected, support⟩
    obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
    exact ⟨_, by simpa only [Renaming.lift_id] using contexts.define types values,
      tracked.define expected (tracked.trackCheck checked verified.comparisons expected run)
        support (run.supported tracked.valueSupport)⟩
  | define _ typed evaluated earlier =>
    obtain ⟨_, contexts, tracked⟩ := earlier
    obtain ⟨_, synthesis, types⟩ := typed.reindexLexical contexts
    have verified := (TypingDerivation.synth synthesis).verified tracked
    obtain ⟨_, run, values⟩ := contexts.evaluate evaluated
    exact ⟨_, by simpa only [Renaming.lift_id] using contexts.define types values,
      tracked.define verified.output (tracked.trackSynthesis synthesis verified.comparisons run)
        (synthesis.supportedType tracked.typeSupport tracked.valueSupport) (run.supported tracked.valueSupport)⟩

end Tartlet.Proofs
