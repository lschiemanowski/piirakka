import Tartlet.Proofs.ComputedValidity
import Tartlet.Proofs.TypingStrengthening

/-!
# Recovering the typing of a captured value

The expected type of a value may only be known to be valid after its
original context was extended. Reforming its read-back in a tracked
representative and reflecting that formation into the original context
provides a valid, convertible type for the original elaboration.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem ReadsType.inEarlierContext {A : Value n} {ρ : Renaming n m}
    (read : ReadsType B normal) (layout : ReindexedValue m (A.rename ρ) B) :
    ∃ original, ReadsType A original ∧ original.rename ρ = normal :=
  ReadsType.beforeRename (type := A) ρ (read.reindexLexical layout.symm)

theorem _root_.Tartlet.Semantics.Checks.reformInEarlierContext {source : SemanticContext n}
    {target : SemanticContext m} {A : Value n} {ρ : Renaming n m}
    (typed : Checks source expression A term) (contexts : ReindexedContexts source target ρ)
    (injective : Function.Injective ρ) (tracked : TrackedContext target)
    (layout : ReindexedValue m (A.rename ρ) B) (expected : TrackedType target B)
    (support : B.Supported target.Reflected) :
    ∃ revised typeExpr typeTerm level, FormsType source typeExpr typeTerm revised level ∧
      Checks source expression revised term ∧
      Conversion.TypesAgree A revised := by
  obtain ⟨normal, read⟩ := expected.readsType tracked.computed
  obtain ⟨original, _, renamed⟩ := ReadsType.inEarlierContext read layout
  obtain ⟨reformed, _, _, formed, agrees⟩ := read.reforms (AlignedContexts.refl tracked) expected
  have expressionRenamed : original.eraseLevels.rename ρ = normal.eraseLevels := by
    rw [← Syntax.eraseLevels_rename, renamed]
  obtain ⟨_, _, originalFormation, _, revisedLayout⟩ :=
    formed.beforeRename contexts injective original.eraseLevels expressionRenamed
  have newExpected := ((TypingDerivation.formation formed).verified tracked).output.asType
  have newSupport := formed.evaluates.supported tracked.valueSupport
  have comparison : DiagonalTypeComparison target target B reformed :=
    TrackedType.compare tracked.computed expected newExpected agrees
  have retargeted := (typed.reindexLexical contexts layout).retarget
    (TypingContextComparison.refl tracked) expected support newExpected newSupport comparison
  obtain ⟨_, originalCheck, renamedTerm⟩ :=
    retargeted.beforeRename contexts injective revisedLayout expression rfl
  cases Syntax.rename_injective injective renamedTerm
  exact ⟨_, _, _, _, originalFormation, originalCheck, agrees.beforeLexical injective layout revisedLayout⟩

private structure ScopeEmbedding (source : SemanticContext n) (target : SemanticContext m)
    (ρ : Renaming n m) : Prop where
  injective : Function.Injective ρ
  denotes : ∀ {A a}, Denotes source A a → Denotes target (A.rename ρ) (a.rename ρ)
  valid : ∀ {A}, ValidType source A → ValidType target (A.rename ρ)

private theorem ScopeEmbedding.beforeBind {source : SemanticContext n} {target : SemanticContext m}
    {A : Value n} {ρ : Renaming (n + 1) m}
    (embedding : ScopeEmbedding (source.bind A) target ρ) (domain : ValidType source A) :
    ScopeEmbedding source target (ρ ∘ Fin.succ) where
  injective := fun _ _ same => Fin.succ_inj.mp (embedding.injective same)
  denotes := fun denoted => by
    simpa only [Value.weaken, Value.rename_comp] using embedding.denotes (.weakenBind domain denoted)
  valid := fun valid => by
    simpa only [Value.weaken, Value.rename_comp] using embedding.valid (.weakenBind domain valid)

private theorem ScopeEmbedding.beforeDefine {source : SemanticContext n} {target : SemanticContext m}
    {A a : Value n} {ρ : Renaming (n + 1) m}
    (embedding : ScopeEmbedding (source.define A a) target ρ)
    (domain : ValidType source A) (value : Denotes source A a) :
    ScopeEmbedding source target (ρ ∘ Fin.succ) where
  injective := fun _ _ same => Fin.succ_inj.mp (embedding.injective same)
  denotes := fun denoted => by
    simpa only [Value.weaken, Value.rename_comp] using embedding.denotes (.weakenDefine domain value denoted)
  valid := fun valid => by
    simpa only [Value.weaken, Value.rename_comp] using embedding.valid (.weakenDefine domain value valid)

private theorem InstantiatedChecking.renameAmbient {source : SemanticContext n} {target : SemanticContext m}
    {type value : Value n} (checking : InstantiatedChecking source term value type) (ρ : Renaming n m)
    (move : ∀ {A a}, Denotes source A a → Denotes target (A.rename ρ) (a.rename ρ)) :
    InstantiatedChecking target term (value.rename ρ) (type.rename ρ) := by
  obtain ⟨_, _, _, _, _, lexical, captured, typed, run, replay⟩ := checking
  exact ⟨_, _, _, _, _, lexical, captured.renameAmbient ρ move, typed, run.rename ρ,
    Value.Reevaluates.renameTarget replay ρ⟩

private theorem checksOrigin {source : SemanticContext n} {target representative : SemanticContext m}
    {A a : Value n} {term : Term n} {ρ : Renaming n m}
    (typed : Checks source expression A term) (evaluated : Evaluates source.values term a)
    (ambient : source.WellFormed) (contexts : ReindexedContexts source representative ρ)
    (embedding : ScopeEmbedding source target ρ) (tracked : TrackedContext representative)
    (layout : ReindexedValue m (A.rename ρ) B) (expected : TrackedType representative B)
    (support : B.Supported representative.Reflected) :
    ∃ revised, ValidType target revised ∧ Conversion.TypesAgree (A.rename ρ) revised ∧
      InstantiatedChecking target term (a.rename ρ) revised := by
  obtain ⟨_, _, _, _, formation, revised, agrees⟩ :=
    typed.reformInEarlierContext contexts embedding.injective tracked layout expected support
  obtain ⟨_, formed, origin, rechecks⟩ := InstantiatedChecking.fromOriginal revised (.formed formation) evaluated ambient
  exact ⟨_, embedding.valid formed, (agrees.trans rechecks).rename ρ,
    InstantiatedChecking.renameAmbient origin ρ embedding.denotes⟩

private theorem checkingOriginAlong {source : SemanticContext n} {A a : Value n}
    (denotes : Denotes source A a) (ambient : source.WellFormed)
    {target representative : SemanticContext m} (layouts : ReindexedContexts target representative id)
    (tracked : TrackedContext representative) {ρ : Renaming n m}
    (contexts : ReindexedContexts source representative ρ) (embedding : ScopeEmbedding source target ρ)
    (valid : ValidType target (A.rename ρ)) :
    ∃ (slots : Nat) (term : Term slots) (revised : Value m), ValidType target revised ∧
      Conversion.TypesAgree (A.rename ρ) revised ∧ InstantiatedChecking target term (a.rename ρ) revised :=
  match n, source, A, a, denotes with
  | _, _, _, _, .checked typed evaluated => by
    obtain ⟨_, layout, expected, support⟩ := valid.represented layouts tracked
    rw [Value.rename_id] at layout
    obtain ⟨_, origin⟩ := checksOrigin typed evaluated ambient contexts embedding tracked layout expected support
    exact ⟨_, _, _, origin⟩
  | _, _, _, _, .synthesized typed evaluated => by
    obtain ⟨_, layout, expected, support⟩ := valid.represented layouts tracked
    rw [Value.rename_id] at layout
    obtain ⟨_, read⟩ := expected.readsType tracked.computed
    obtain ⟨_, original, _⟩ := ReadsType.inEarlierContext read layout
    have checked := Checks.conv typed (Conversion.TypesAgree.refl original)
    obtain ⟨_, origin⟩ := checksOrigin checked evaluated ambient contexts embedding tracked layout expected support
    exact ⟨_, _, _, origin⟩
  | _, _, _, _, .instantiated lexical captured formed typed typeRun bodyRun => by
    obtain ⟨_, layout, expected, _⟩ := valid.represented layouts tracked
    rw [Value.rename_id] at layout
    obtain ⟨_, read⟩ := expected.readsType tracked.computed
    have original := read.reindexLexical layout.symm
    have replay := formed.evaluates.reevaluates typeRun (captured.realizesValues lexical)
    have lexicalType := ((TypingDerivation.formation formed).verified lexical.tracked).output.asType
    have lexicalSupport := formed.evaluates.supported lexical.tracked.valueSupport
    exact ⟨_, _, _, valid, Conversion.TypesAgree.refl original,
      ⟨_, _, _, _, _, lexical, captured.renameAmbient ρ embedding.denotes, ⟨typed, lexicalType, lexicalSupport⟩,
        bodyRun.rename ρ, Value.Reevaluates.renameTarget replay ρ⟩⟩
  | _, _, _, _, .weakenBind domain earlier => by
    simpa only [Value.weaken, Value.rename_comp] using
      checkingOriginAlong earlier (ambient.beforeExtension rfl rfl) layouts tracked
        (contexts.beforeExtension rfl rfl) (embedding.beforeBind domain)
        (by simpa only [Value.weaken, Value.rename_comp] using valid)
  | _, _, _, _, .weakenDefine domain defined earlier => by
    simpa only [Value.weaken, Value.rename_comp] using
      checkingOriginAlong earlier (ambient.beforeExtension rfl rfl) layouts tracked
        (contexts.beforeExtension rfl rfl) (embedding.beforeDefine domain defined)
        (by simpa only [Value.weaken, Value.rename_comp] using valid)
termination_by structural denotes

/-- A denotation with a valid type comes from a typed lexical computation
    at a convertible type. The computation returns the exact original value
    and keeps every saved slot, including after ambient weakening. -/
theorem _root_.Tartlet.Semantics.Denotes.checkingOrigin {context : SemanticContext n} {A a : Value n}
    (denotes : Denotes context A a) (ambient : context.WellFormed) (valid : ValidType context A) :
    ∃ (slots : Nat) (term : Term slots) (revised : Value n), ValidType context revised ∧
      Conversion.TypesAgree A revised ∧ InstantiatedChecking context term a revised := by
  obtain ⟨_, layouts, tracked⟩ := ambient.represented
  have embedding : ScopeEmbedding context context id :=
    ⟨fun _ _ eq => eq, fun evidence => by simpa only [Value.rename_id] using evidence,
      fun evidence => by simpa only [Value.rename_id] using evidence⟩
  simpa only [Value.rename_id] using
    checkingOriginAlong denotes ambient layouts tracked layouts embedding
      (by simpa only [Value.rename_id] using valid)

/-- Lookup preserves exact validity of the slot type and supplies the
    computation that produced the slot's value. The same statement covers
    supplied arguments and transparent definitions. -/
theorem InstantiatedSynthesis.variableOrigin {context : SemanticContext n} {A a : Value n}
    (lookup : InstantiatedSynthesis context (.var slot) a A) (ambient : context.WellFormed) :
    ValidType context A ∧
      ∃ (slots : Nat) (term : Term slots) (revised : Value n), ValidType context revised ∧
        Conversion.TypesAgree A revised ∧ InstantiatedChecking context term a revised := by
  obtain ⟨valid, denotes⟩ := lookup.lookup ambient
  exact ⟨valid, denotes.checkingOrigin ambient valid⟩

end Tartlet.Proofs
