import Tartlet.Proofs.ContextCorrectness
import Tartlet.Proofs.LexicalReevaluation
import Tartlet.Proofs.TypingRetargeting

/-!
# A syntactic telescope for a semantic context

The telescope may use re-formed declarations. Its definitions keep
their original elaborations. Instantiating the telescope at a copy of
the original slots therefore recovers the exact captured environment.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- A typed capture has a corresponding assignment that models the
    lexical context. Evaluation can transfer between the two assignments. -/
theorem _root_.Tartlet.Semantics.Instantiates.relatedSlots {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) :
    ∃ representative : Environment n slots, ReindexedSlots env representative id id ∧
      RelatedSubstitution .standard lexical representative representative representative representative := by
  obtain ⟨_, contexts, tracked⟩ := ambient.represented
  obtain ⟨_, layouts, saved, _⟩ := captured.represented wellFormed contexts tracked
  exact ⟨_, by simpa only [Environment.rename_id] using layouts,
    saved.capture.atIdentity tracked.computed saved.replay⟩

/-- A comparison valid under lexical substitution applies to the
    actual captured values. The representative supplies a modeled
    substitution, and its replays transfer to the original slots. -/
theorem TypingContextComparison.replayAgreement {context : SemanticContext n}
    {source target : SemanticContext slots} {env : Environment n slots} {D E : Value slots}
    (contexts : TypingContextComparison source target) (captured : Instantiates context telescope env)
    (wellFormed : Context.WellFormed telescope target) (ambient : context.WellFormed)
    (left : StableType source D) (right : StableType target E)
    (compare : DiagonalTypeComparison source target D E) :
    ∃ A B, Value.Reevaluates env D A ∧ Value.Reevaluates env E B ∧ Conversion.TypesAgree A B := by
  obtain ⟨_, layouts, assigned⟩ := captured.relatedSlots wellFormed ambient
  have original := contexts.reuse assigned
  obtain ⟨_, _, _, _, representedLeft, _, _⟩ := left original
  obtain ⟨_, _, _, _, representedRight, _, _⟩ := right assigned
  obtain ⟨model, _, _⟩ := compare original assigned representedLeft representedRight
  have reverse : ReindexedSlots _ env id id := fun slot => (layouts slot).symm
  obtain ⟨_, rawLeft, typesL⟩ := representedLeft.inCorrespondingSlots reverse
  obtain ⟨_, rawRight, typesR⟩ := representedRight.inCorrespondingSlots reverse
  exact ⟨_, _, rawLeft, rawRight, model.typesAgree.reindexLexical typesL typesR⟩

theorem _root_.Tartlet.Semantics.Instantiates.replayAgreement {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D E : Value slots}
    (captured : Instantiates context telescope env)
    (wellFormed : Context.WellFormed telescope lexical) (ambient : context.WellFormed)
    (left : StableType lexical D) (right : StableType lexical E)
    (compare : DiagonalTypeComparison lexical lexical D E) :
    ∃ A B, Value.Reevaluates env D A ∧ Value.Reevaluates env E B ∧ Conversion.TypesAgree A B :=
  (TypingContextComparison.refl wellFormed.tracked).replayAgreement captured wellFormed ambient left right compare

private structure CopiedSlots (source : SemanticContext n) (target : SemanticContext m)
    (ρ : Renaming n m) : Prop where
  types : ∀ slot, target.types.lookup (ρ slot) = (source.types.lookup slot).rename ρ
  values : ∀ slot, target.values.lookup (ρ slot) = (source.values.lookup slot).rename ρ

private theorem CopiedSlots.beforeExtension {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {target : SemanticContext m} {ρ : Renaming (n + 1) m} {A value : Value (n + 1)}
    (copy : CopiedSlots extended target ρ)
    (types : extended.types = source.types.weaken.extend A)
    (values : extended.values = source.values.weaken.extend value) :
    CopiedSlots source target (ρ ∘ Fin.succ) where
  types := fun slot => by
    simpa only [types, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.rename_comp] using copy.types slot.succ
  values := fun slot => by
    simpa only [values, Function.comp_apply, Environment.lookup, Fin.cases_succ, Environment.weaken,
      Environment.lookup_rename, Value.rename_comp] using copy.values slot.succ

private def CapturesContext (source : SemanticContext n) (telescope : Context n) : Prop :=
  ∀ {m} {target : SemanticContext m} {ρ : Renaming n m}, CopiedSlots source target ρ →
    Instantiates target telescope (source.values.rename ρ)

private theorem CapturesContext.bind {source : SemanticContext n} {A D : Value n}
    (captured : CapturesContext source telescope) (domain : Evaluates source.values term D)
    (agrees : Conversion.TypesAgree A D) :
    CapturesContext (source.bind A) (.bind telescope term) := by
  intro _ target ρ copy
  have earlier := captured (copy.beforeExtension rfl rfl)
  have typeAtSlot : target.types.lookup (ρ 0) = A.rename (ρ ∘ Fin.succ) := by
    simpa only [SemanticContext.bind, Environment.lookup, Fin.cases_zero, Value.weaken, Value.rename_comp]
      using copy.types 0
  have valueAtSlot : target.values.lookup (ρ 0) = A.freshNeutral.rename ρ := copy.values 0
  have synth := Synthesizes.var (context := target) (ρ 0)
  rw [typeAtSlot] at synth
  have value := Evaluates.var (env := target.values) (ρ 0)
  rw [valueAtSlot] at value
  have supplied : Denotes target (D.rename (ρ ∘ Fin.succ)) (A.freshNeutral.rename ρ) :=
    .checked (.conv synth (agrees.rename (ρ ∘ Fin.succ))) value
  have instantiated := Instantiates.bind earlier (domain.rename (ρ ∘ Fin.succ)) supplied
  simpa only [SemanticContext.bind, Environment.rename, Environment.weaken, Environment.rename_comp] using instantiated

private theorem CapturesContext.define {source : SemanticContext n} {A a : Value n}
    (captured : CapturesContext source telescope) (value : Evaluates source.values body a) :
    CapturesContext (source.define A a) (.define telescope type body) := by
  intro _ target ρ copy
  have earlier := captured (copy.beforeExtension rfl rfl)
  have instantiated := Instantiates.define (type := type) earlier (value.rename (ρ ∘ Fin.succ))
  simpa only [SemanticContext.define, Environment.rename, Environment.weaken, Environment.rename_comp,
    Value.weaken, Value.rename_comp] using instantiated

private theorem CapturesContext.identity {source : SemanticContext n}
    (captures : CapturesContext source telescope) : Instantiates source telescope source.values := by
  have slots : CopiedSlots source source id := ⟨fun _ => (Value.rename_id _).symm, fun _ => (Value.rename_id _).symm⟩
  simpa only [Environment.rename_id] using captures slots

private theorem DiagonalTypeComparison.transLeft {source target : SemanticContext n} {A B C : Value n}
    (left : DiagonalTypeComparison source source A B) (right : DiagonalTypeComparison source target B C)
    (stable : StableType source B) : DiagonalTypeComparison source target A C := by
  intro _ _ _ _ _ _ original revised first last
  obtain ⟨_, _, _, _, middle, _, _⟩ := stable original
  obtain ⟨_, i, modelL⟩ := left original original first middle
  obtain ⟨_, _, modelR⟩ := right original revised middle last
  obtain ⟨joint, modeled⟩ := modelL.compose_at_left_level modelR
  exact ⟨joint, i, modeled⟩

/-- Reform the source type, then carry its elaboration to the telescope.
    The source formation is kept to justify the same term in an
    instantiation of the telescope. -/
private theorem TypingContextComparison.reformDeclaration {source target : SemanticContext n} {A : Value n}
    (contexts : TypingContextComparison source target) (type : TrackedType source A) :
    ∃ expression term B C level, FormsType source expression term B level ∧ FormsType target expression term C level ∧
      Conversion.TypesAgree A B ∧ DiagonalTypeComparison source target A C := by
  obtain ⟨_, quoted⟩ := type.readsType contexts.original.computed
  obtain ⟨_, level, _, formed, agrees⟩ := quoted.reforms (AlignedContexts.refl contexts.original) type
  have code := ((TypingDerivation.formation formed).verified contexts.original).output.asType
  have comparison : DiagonalTypeComparison source source A _ :=
    TrackedType.compare contexts.original.computed type code agrees
  obtain ⟨_, revised, comparable⟩ := formed.retarget contexts
  exact ⟨_, _, _, _, level, formed, revised, agrees, DiagonalTypeComparison.transLeft comparison comparable code.stable⟩

/-- Retype a checked elaboration at the expected type re-formed in the
    revised telescope. The term and the original universe indices are
    retained in the new derivation. -/
theorem TypingContextComparison.reformCheck {source target : SemanticContext n} {A : Value n}
    (contexts : TypingContextComparison source target) (type : TrackedType source A)
    (support : A.Supported source.Reflected) (checked : Checks source expression A term) :
    ∃ B typeExpr typeTerm level, FormsType target typeExpr typeTerm B level ∧
      Checks target expression B term ∧ TrackedType target B ∧ B.Supported target.Reflected ∧
      DiagonalTypeComparison source target A B := by
  obtain ⟨_, _, _, _, _, _, formed, _, comparable⟩ := contexts.reformDeclaration type
  have revised := ((TypingDerivation.formation formed).verified contexts.revised).output.asType
  have revisedSupport := formed.evaluates.supported contexts.revised.valueSupport
  exact ⟨_, _, _, _, formed, checked.retarget contexts type support revised revisedSupport comparable,
    revised, revisedSupport, comparable⟩

private def SyntacticRepresentative (source : SemanticContext n) : Prop :=
  ∃ (telescope : Context n) (lexical modeled : SemanticContext n),
    Context.WellFormed telescope lexical ∧ ReindexedContexts source modeled id ∧
    TypingContextComparison modeled lexical ∧ CapturesContext source telescope

private theorem ReindexedValue.ofIdentity {A B : Value n}
    (layout : ReindexedValue n (A.rename id) B) : ReindexedValue n A B := by
  simpa only [Value.rename_id] using layout

private theorem SemanticContext.WellFormed.syntacticRepresentative {source : SemanticContext n}
    (wellFormed : source.WellFormed) : SyntacticRepresentative source := by
  induction wellFormed with
  | empty =>
    exact ⟨.empty, .empty, .empty, .empty, ReindexedContexts.refl _, TypingContextComparison.refl TrackedContext.empty,
      fun _ => .empty⟩
  | bind _ valid earlier =>
    obtain ⟨_, _, _, lexical, layouts, contexts, captured⟩ := earlier
    obtain ⟨_, rawLayouts, beyond, support⟩ := valid.represented layouts contexts.original
    have originals := rawLayouts.ofIdentity
    obtain ⟨_, _, _, _, _, formed, revised, agrees, types⟩ := contexts.reformDeclaration beyond
    obtain ⟨_, rawFormed, reconstructed⟩ := layouts.symm.formType formed
    have rawAgreement := agrees.reindexLexical originals.symm reconstructed
    have expected := ((TypingDerivation.formation revised).verified contexts.revised).output.asType
    exact ⟨_, _, _, .bind lexical revised.rechecksElaboration, layouts.bindAtId originals,
      contexts.bind beyond support expected (revised.evaluates.supported contexts.revised.valueSupport) types,
      captured.bind rawFormed.evaluates rawAgreement⟩
  | defineChecked _ declaration checked evaluated earlier =>
    obtain ⟨_, _, _, lexical, layouts, contexts, captured⟩ := earlier
    obtain ⟨_, formed, domains⟩ := layouts.formType declaration
    obtain ⟨_, revised, types⟩ := formed.retarget contexts
    have original := ((TypingDerivation.formation formed).verified contexts.original).output.asType
    have expected := ((TypingDerivation.formation revised).verified contexts.revised).output.asType
    have supportL := formed.evaluates.supported contexts.original.valueSupport
    have supportR := revised.evaluates.supported contexts.revised.valueSupport
    have left := layouts.check checked domains
    have right := left.retarget contexts original supportL expected supportR types
    obtain ⟨_, runL, values⟩ := layouts.eval evaluated
    obtain ⟨_, runR, _⟩ := contexts.revised.evalCheck expected supportR right
    exact ⟨_, _, _, .define lexical revised.rechecksElaboration right.rechecksElaboration runR,
      layouts.defineAtId domains values,
      contexts.define original supportL expected supportR types left runL right runR, captured.define evaluated⟩
  | define _ typed evaluated earlier =>
    obtain ⟨_, _, _, lexical, layouts, contexts, captured⟩ := earlier
    obtain ⟨_, synthesized, domains⟩ := layouts.synthesize typed
    have original := ((TypingDerivation.synth synthesized).verified contexts.original).output
    obtain ⟨_, read⟩ := original.readsType contexts.original.computed
    obtain ⟨_, _, _, _, _, _, revised, _, types⟩ := contexts.reformDeclaration original
    have expected := ((TypingDerivation.formation revised).verified contexts.revised).output.asType
    have supportL := synthesized.supportedType contexts.original.typeSupport contexts.original.valueSupport
    have supportR := revised.evaluates.supported contexts.revised.valueSupport
    have left := Checks.conv synthesized (Conversion.TypesAgree.refl read)
    have right := left.retarget contexts original supportL expected supportR types
    obtain ⟨_, runL, values⟩ := layouts.eval evaluated
    obtain ⟨_, runR, _⟩ := contexts.revised.evalCheck expected supportR right
    exact ⟨_, _, _, .define lexical revised.rechecksElaboration right.rechecksElaboration runR,
      layouts.defineAtId domains values,
      contexts.define original supportL expected supportR types left runL right runR, captured.define evaluated⟩

def ReplayedDeclarationsAgree (source lexical : SemanticContext n) : Prop :=
  ∀ slot {revised}, Value.Reevaluates source.values (lexical.types.lookup slot) revised →
    Conversion.TypesAgree (source.types.lookup slot) revised

private theorem Instantiates.declarationsAgree {source modeled lexical : SemanticContext n}
    (captured : Instantiates source telescope source.values) (wellFormed : source.WellFormed)
    (lexicalWF : Context.WellFormed telescope lexical) (layouts : ReindexedContexts source modeled id)
    (contexts : TypingContextComparison modeled lexical) : ReplayedDeclarationsAgree source lexical := by
  intro slot _ replay
  obtain ⟨_, _, former, later, agrees⟩ := contexts.replayAgreement captured lexicalWF wellFormed
    (contexts.original.declaration slot).stable (contexts.revised.declaration slot).stable (contexts.declarations slot)
  cases replay.deterministic later
  have layout := (layouts.types slot).ofIdentity.replays
    (ReindexedSlots.refl source.values) (wellFormed.replays.2.lookup slot) former
  exact agrees.reindexLexical layout.symm (ReindexedValue.refl _)

/-- The witness retains the original environment and can type the
    original elaboration in its syntactic telescope. -/
theorem _root_.Tartlet.Semantics.FormsType.inSyntacticContext {context : SemanticContext n}
    (formed : FormsType context expression term type level) (wellFormed : context.WellFormed) :
    ∃ (telescope : Context n) (lexical : SemanticContext n) (lexicalType : Value n),
      Context.WellFormed telescope lexical ∧ Instantiates context telescope context.values ∧
      ReplayedDeclarationsAgree context lexical ∧
      FormsType lexical expression term lexicalType level := by
  obtain ⟨_, _, _, lexical, layouts, comparison, captured⟩ :=
    SemanticContext.WellFormed.syntacticRepresentative wellFormed
  obtain ⟨_, typed, _⟩ := layouts.formType formed
  obtain ⟨_, formed, _⟩ := typed.retarget comparison
  exact ⟨_, _, _, lexical, captured.identity,
    Instantiates.declarationsAgree captured.identity wellFormed lexical layouts comparison, formed⟩

theorem _root_.Tartlet.Semantics.Synthesizes.inSyntacticContext {context : SemanticContext n}
    (typed : Synthesizes context expression term type) (wellFormed : context.WellFormed) :
    ∃ (telescope : Context n) (lexical : SemanticContext n) (lexicalType : Value n),
      Context.WellFormed telescope lexical ∧ Instantiates context telescope context.values ∧
      ReplayedDeclarationsAgree context lexical ∧
      Synthesizes lexical expression term lexicalType ∧
      ∃ replayed, Value.Reevaluates context.values lexicalType replayed ∧ Conversion.TypesAgree type replayed := by
  obtain ⟨_, _, _, lexical, layouts, comparison, captured⟩ :=
    SemanticContext.WellFormed.syntacticRepresentative wellFormed
  obtain ⟨_, synthesized, typeLayout⟩ := layouts.synthesize typed
  obtain ⟨_, revised, comparable⟩ := synthesized.retarget comparison
  have first := ((TypingDerivation.synth synthesized).verified comparison.original).output
  have second := ((TypingDerivation.synth revised).verified comparison.revised).output
  obtain ⟨_, _, left, right, agrees⟩ :=
    comparison.replayAgreement captured.identity lexical wellFormed first.stable second.stable comparable
  have exactType := typed.replaysType wellFormed.replays.2 wellFormed.replays.1
  have actual := typeLayout.replays (ReindexedSlots.refl context.values) exactType left
  exact ⟨_, _, _, lexical, captured.identity,
    Instantiates.declarationsAgree captured.identity wellFormed lexical layouts comparison, revised, _, right,
    agrees.reindexLexical actual.symm (ReindexedValue.refl _)⟩

theorem _root_.Tartlet.Semantics.Checks.inSyntacticContext {context : SemanticContext n} {A : Value n}
    (checked : Checks context expression A term) (valid : ValidType context A) (wellFormed : context.WellFormed) :
    ∃ (telescope : Context n) (lexical : SemanticContext n) (lexicalType : Value n),
      Context.WellFormed telescope lexical ∧ Instantiates context telescope context.values ∧
      ReplayedDeclarationsAgree context lexical ∧
      Checks lexical expression lexicalType term ∧ TrackedType lexical lexicalType ∧
      lexicalType.Supported lexical.Reflected ∧
      (∃ typeExpr typeTerm level, FormsType lexical typeExpr typeTerm lexicalType level) ∧
      ∃ replayed, Value.Reevaluates context.values lexicalType replayed ∧ Conversion.TypesAgree A replayed := by
  obtain ⟨_, _, _, lexical, layouts, comparison, captured⟩ :=
    SemanticContext.WellFormed.syntacticRepresentative wellFormed
  obtain ⟨_, typeLayout, tracked, support⟩ := valid.represented layouts comparison.original
  have typeLayout := typeLayout.ofIdentity
  have original := layouts.check checked typeLayout
  obtain ⟨_, _, _, _, formed, revised, expected, supported, comparable⟩ := comparison.reformCheck tracked support original
  obtain ⟨_, _, left, right, agrees⟩ :=
    comparison.replayAgreement captured.identity lexical wellFormed tracked.stable expected.stable comparable
  have actual := typeLayout.replays (ReindexedSlots.refl context.values)
    (valid.replaysType wellFormed.replays.1) left
  exact ⟨_, _, _, lexical, captured.identity,
    Instantiates.declarationsAgree captured.identity wellFormed lexical layouts comparison,
    revised, expected, supported, ⟨_, _, _, formed⟩, _, right,
    agrees.reindexLexical actual.symm (ReindexedValue.refl _)⟩

end Tartlet.Proofs
