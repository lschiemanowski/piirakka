import Tartlet.Proofs.InductionIntroductions

/-!
# Using the introductions of context declarations

A syntactic telescope can re-form the types of the declarations while
keeping their exact stored values. The agreement at each replayed
declaration lets evaluation use the introduction of that slot.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def ContextIntroductions (context : SemanticContext n) : Prop :=
  ∀ slot, IntroductionOrigin context (context.types.lookup slot) (context.values.lookup slot)

theorem ContextIntroductions.inSyntacticCapture {context lexical : SemanticContext n}
    (origins : ContextIntroductions context) (lexicalWF : Context.WellFormed telescope lexical)
    (captured : Instantiates context telescope context.values) (agrees : ReplayedDeclarationsAgree context lexical) :
    IntroductionCapture context telescope lexical context.values :=
  ⟨lexicalWF, captured, fun {slot _} replay => (origins slot).converted (agrees slot replay)⟩

theorem ContextIntroductions.synthesize {context : SemanticContext n}
    (origins : ContextIntroductions context) (ambient : context.WellFormed)
    (typed : Synthesizes context expression term type) (run : Evaluates context.values term value) :
    IntroductionOrigin context type value := by
  obtain ⟨_, _, _, lexical, captured, declarations, revised, _, replay, agrees⟩ := typed.inSyntacticContext ambient
  have result := (Evaluates.introductions run ambient).synthesize
    (origins.inSyntacticCapture lexical captured declarations) revised replay
  exact .converted result agrees.symm

theorem ContextIntroductions.check {context : SemanticContext n} {A : Value n}
    (origins : ContextIntroductions context) (ambient : context.WellFormed)
    (typed : Checks context expression A term) (valid : ValidType context A)
    (run : Evaluates context.values term value) :
    IntroductionOrigin context A value := by
  obtain ⟨_, _, _, lexical, captured, declarations, revised, expected, support, _, _, replay, agrees⟩ :=
    typed.inSyntacticContext valid ambient
  have result := (Evaluates.introductions run ambient).check
    (origins.inSyntacticCapture lexical captured declarations) ⟨revised, expected, support⟩ replay
  exact .converted result agrees.symm

theorem ContextIntroductions.form {context : SemanticContext n}
    (origins : ContextIntroductions context) (ambient : context.WellFormed)
    (formed : FormsType context expression term type level) :
    IntroductionOrigin context (.universe level) type := by
  cases formed with
  | type typed run => exact origins.synthesize ambient typed run

def DependentTypeParts (context : SemanticContext n) : Value n → Prop
  | .pi domain codomain | .sigma domain codomain =>
    ValidType context domain ∧
      ∀ {argument result}, Denotes context domain argument →
        AppliesClosure codomain argument result → ValidType context result
  | .eq carrier first last => ValidType context carrier ∧
    Denotes context carrier first ∧ Denotes context carrier last
  | _ => True

theorem IntroductionOrigin.dependentParts {context : SemanticContext n} {A value : Value n}
    (origin : IntroductionOrigin context A value) (ambient : context.WellFormed) :
    DependentTypeParts context value := by
  have introduced := origin.view ambient.trackedExact.computed
  cases value with
  | pi => obtain ⟨_, _, _, _, formed⟩ := introduced; exact formed.pi
  | sigma => obtain ⟨_, _, _, _, formed⟩ := introduced; exact formed.sigma
  | eq => obtain ⟨_, _, _, _, _, formed⟩ := introduced; exact formed.equality
  | _ => exact True.intro

private structure IntroductionExtension (source : SemanticContext n) (target : SemanticContext m)
    (rename : Renaming n m) : Prop where
  tracked : TrackedExtension source target rename
  denotes : ∀ {A a}, Denotes source A a → Denotes target (A.rename rename) (a.rename rename)
  origins : ∀ {A a}, IntroductionOrigin source A a → IntroductionOrigin target (A.rename rename) (a.rename rename)

private theorem IntroductionExtension.refl {context : SemanticContext n} (ambient : context.WellFormed) :
    IntroductionExtension context context id :=
  ⟨.refl ambient.trackedExact, fun denotes => by simpa only [Value.rename_id] using denotes,
    fun origin => by simpa only [Value.rename_id] using origin⟩

private theorem IntroductionExtension.before {source : SemanticContext n} {extended : SemanticContext (n + 1)}
    {target : SemanticContext m} {rename : Renaming (n + 1) m} {A : Value n} {value : Value (n + 1)}
    (extension : IntroductionExtension extended target rename) (earlier : source.WellFormed)
    (types : extended.types = source.types.weaken.extend A.weaken)
    (values : extended.values = source.values.weaken.extend value)
    (move : ∀ {B b}, Denotes source B b → Denotes extended B.weaken b.weaken) :
    IntroductionExtension source target (rename ∘ Fin.succ) where
  tracked := (TrackedExtension.extend (.refl earlier.trackedExact) types values extension.tracked.sourceTracked).compose
    extension.tracked
  denotes := fun evidence => by
    simpa only [Value.weaken, Value.rename_comp] using extension.denotes (move evidence)
  origins := fun evidence => by
    simpa only [Value.weaken, Value.rename_comp] using
      extension.origins (evidence.weakenAcross earlier types values move)

private def PrefixIntroductions (target : SemanticContext m) : Prop :=
  ∀ {n} {source : SemanticContext n} {rename : Renaming n m},
    TrackedExtension source target rename → ContextIntroductions source

mutual
  private theorem denotationIntroductionsAlong {source : SemanticContext n} {target : SemanticContext m}
      {A a : Value n} {rename : Renaming n m} (denotes : Denotes source A a)
      (extension : IntroductionExtension source target rename) (ambient : target.WellFormed)
      (known : PrefixIntroductions target) (expected : TrackedType target (A.rename rename))
      (support : (A.rename rename).Supported target.Reflected) :
      IntroductionOrigin target (A.rename rename) (a.rename rename) :=
    match n, source, A, a, denotes with
    | _, _, _, _, .checked typed evaluated => by
      obtain ⟨_, _, _, _, formed, checked, agrees⟩ := typed.reformInEarlierContext extension.tracked.reindexedContexts
        extension.tracked.injective ambient.trackedExact (ReindexedValue.refl _) expected support
      have origin := (known extension.tracked).check (extension.tracked.sourceWellFormed ambient)
        checked (.formed formed) evaluated
      exact .converted (extension.origins origin) (agrees.rename rename).symm
    | _, _, _, _, .synthesized typed evaluated =>
      extension.origins ((known extension.tracked).synthesize (extension.tracked.sourceWellFormed ambient) typed evaluated)
    | _, _, _, _, .instantiated lexical captured formed checked typeRun run => by
      have saved := instantiationIntroductionsAlong captured lexical extension ambient known
      have replay := formed.evaluates.reevaluates (typeRun.rename rename)
        (saved.instantiates.realizesValues lexical)
      exact (Evaluates.introductions (run.rename rename) ambient).check saved
        (TrackedCheck.atFormation checked formed lexical.tracked) replay
    | _, _, _, _, .weakenBind domain earlier => by
      have wellFormed := (extension.tracked.sourceWellFormed ambient).beforeExtension rfl rfl
      have before := extension.before wellFormed rfl rfl (.weakenBind domain ·)
      simpa only [Value.weaken, Value.rename_comp] using
        denotationIntroductionsAlong earlier before ambient known
          (by simpa only [Value.weaken, Value.rename_comp] using expected)
          (by simpa only [Value.weaken, Value.rename_comp] using support)
    | _, _, _, _, .weakenDefine domain defined earlier => by
      have wellFormed := (extension.tracked.sourceWellFormed ambient).beforeExtension rfl rfl
      have before := extension.before wellFormed rfl rfl (.weakenDefine domain defined ·)
      simpa only [Value.weaken, Value.rename_comp] using
        denotationIntroductionsAlong earlier before ambient known
          (by simpa only [Value.weaken, Value.rename_comp] using expected)
          (by simpa only [Value.weaken, Value.rename_comp] using support)
  termination_by structural denotes

  private theorem instantiationIntroductionsAlong {source : SemanticContext n} {target : SemanticContext m}
      {env : Environment n slots} {lexical : SemanticContext slots} {rename : Renaming n m}
      (instantiated : Instantiates source telescope env) (wellFormed : Context.WellFormed telescope lexical)
      (extension : IntroductionExtension source target rename) (ambient : target.WellFormed)
      (known : PrefixIntroductions target) :
      IntroductionCapture target telescope lexical (env.rename rename) :=
    match instantiated, wellFormed with
    | .empty, .empty => ⟨.empty, .empty, OriginEnvironment.empty⟩
    | .bind prior domainRun argument, .bind lexical formed => by
      have saved := instantiationIntroductionsAlong prior lexical extension ambient known
      have evaluated := domainRun.rename rename
      have valid := ValidType.instantiated lexical saved.instantiates formed evaluated
      have origin := denotationIntroductionsAlong argument extension ambient known (valid.trackedExact ambient)
        (valid.supported ambient.trackedExact.valueSupport)
      have replay := formed.evaluates.reevaluates evaluated (saved.instantiates.realizesValues lexical)
      exact ⟨.bind lexical formed, .bind saved.instantiates evaluated (extension.denotes argument),
        OriginEnvironment.bind saved.origins replay origin⟩
    | .define prior run, .define lexical formed checked sourceRun => by
      have saved := instantiationIntroductionsAlong prior lexical extension ambient known
      obtain ⟨_, typeRun⟩ := formed.evaluatesInInstantiation lexical saved.instantiates ambient
      have replay := formed.evaluates.reevaluates typeRun (saved.instantiates.realizesValues lexical)
      have evaluated := run.rename rename
      have origin := (Evaluates.introductions evaluated ambient).check saved
        (TrackedCheck.atFormation checked formed lexical.tracked) replay
      exact ⟨.define lexical formed checked sourceRun, .define saved.instantiates evaluated,
        OriginEnvironment.define saved.origins replay origin⟩
  termination_by structural instantiated
end

private theorem PrefixIntroductions.ofSmaller {context : SemanticContext n} (ambient : context.WellFormed)
    (current : ContextIntroductions context)
    (earlier : ∀ {m} {source : SemanticContext m}, m < n → source.WellFormed → ContextIntroductions source) :
    PrefixIntroductions context := by
  intro _ _ _ path
  have wellFormed := path.sourceWellFormed ambient
  cases path with
  | refl => exact current
  | extend shorter => exact earlier (Nat.lt_succ_of_le shorter.scope_le) wellFormed

private theorem validTypeParts {context : SemanticContext n} {A : Value n} (valid : ValidType context A)
    (ambient : context.WellFormed) (known : PrefixIntroductions context) : DependentTypeParts context A := by
  obtain ⟨level, denoted⟩ := valid.denotesUniverse
  have expected : TrackedType context ((Value.universe level).rename id) := TrackedType.universe level
  have origin := denotationIntroductionsAlong denoted (IntroductionExtension.refl ambient)
    ambient known expected (by trivial)
  simpa only [Value.rename_id] using origin.dependentParts ambient

private theorem contextSynthesisValid {context : SemanticContext n}
    (ambient : context.WellFormed) (lookup : ∀ slot, ValidType context (context.types.lookup slot))
    (parts : ∀ {A}, ValidType context A → DependentTypeParts context A)
    (typed : Synthesizes context expression term type) : ValidType context type :=
  match typed with
  | .var slot => lookup slot
  | .universe _ | .nat | .atom | .trivial | .absurd | .pi .. | .sigma .. | .eq .. =>
    .formed (.type (.universe _) (.universe _))
  | .ann formed _ | .indAbsurd _ formed => .formed formed
  | .app function argument evaluated applied => by
    obtain ⟨_, fiber⟩ := parts (contextSynthesisValid ambient lookup parts function)
    exact fiber (.checked argument evaluated) applied
  | .car pair => by
    obtain ⟨domain, _⟩ := parts (contextSynthesisValid ambient lookup parts pair)
    exact domain
  | .cdr pair evaluated first applied => by
    obtain ⟨_, fiber⟩ := parts (contextSynthesisValid ambient lookup parts pair)
    exact fiber (.synthesized (.car pair) (.car evaluated first)) applied
  | .indNat target motive _ _ _ evaluated applied =>
    validFamilyFiber_of_rigidDomain (.formed (.type .nat .nat)) .nat motive (.checked target evaluated) applied
  | .replace proof motive _ _ applied => by
    obtain ⟨carrier, _, endpoint⟩ := parts (contextSynthesisValid ambient lookup parts proof)
    exact validFamilyFiber ambient carrier motive endpoint applied
termination_by structural typed

private structure VerifiedContext (context : SemanticContext n) : Prop where
  introductions : ContextIntroductions context
  declarations : ∀ slot, ValidType context (context.types.lookup slot)
  dependent : ∀ {A}, ValidType context A → DependentTypeParts context A
  synthesis : ∀ {expression term A}, Synthesizes context expression term A → ValidType context A

private theorem freshIntroduction {context : SemanticContext n} {A : Value n} :
    IntroductionOrigin (context.bind A) A.weaken A.freshNeutral :=
  .ordinary trivial

private theorem extendedContextEvidence {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A : Value n} {a : Value (n + 1)}
    (ambient : context.WellFormed) (prior : VerifiedContext context)
    (types : extended.types = context.types.weaken.extend A.weaken)
    (values : extended.values = context.values.weaken.extend a)
    (atHead : IntroductionOrigin extended A.weaken a) (headType : ValidType extended A.weaken)
    (moveDenotes : ∀ {B b}, Denotes context B b → Denotes extended B.weaken b.weaken)
    (moveType : ∀ {B}, ValidType context B → ValidType extended B.weaken) :
    ContextIntroductions extended ∧ ∀ slot, ValidType extended (extended.types.lookup slot) := by
  constructor
  · intro slot
    refine Fin.cases ?_ (fun earlier => ?_) slot
    · simpa only [types, values, Environment.lookup, Fin.cases_zero] using atHead
    · simpa only [types, values, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename,
        Value.weaken] using (prior.introductions earlier).weakenAcross ambient types values moveDenotes
  · intro slot
    refine Fin.cases ?_ (fun earlier => ?_) slot
    · simpa only [types, Environment.lookup, Fin.cases_zero] using headType
    · simpa only [types, Environment.lookup, Fin.cases_succ, Environment.weaken, Environment.lookup_rename,
        Value.weaken] using moveType (prior.declarations earlier)

private theorem verifyContext {context : SemanticContext n} (ambient : context.WellFormed) : VerifiedContext context := by
  induction n using Nat.strongRecOn with
  | ind n earlier =>
    have finish {source : SemanticContext n} (wellFormed : source.WellFormed)
        (origins : ContextIntroductions source)
        (declarations : ∀ slot, ValidType source (source.types.lookup slot)) : VerifiedContext source := by
      have known : PrefixIntroductions source := @PrefixIntroductions.ofSmaller n source wellFormed origins
        (fun {_} {_} smaller wf => (earlier _ smaller wf).introductions)
      have parts : ∀ {A}, ValidType source A → DependentTypeParts source A :=
        fun valid => validTypeParts valid wellFormed known
      exact ⟨origins, declarations, parts, fun typed => contextSynthesisValid wellFormed declarations parts typed⟩
    cases ambient with
    | empty => exact finish .empty (fun slot => Fin.elim0 slot) (fun slot => Fin.elim0 slot)
    | bind wellFormed domain =>
      have prior := earlier _ (Nat.lt_succ_self _) wellFormed
      obtain ⟨origins, declarations⟩ := extendedContextEvidence wellFormed prior rfl rfl
        freshIntroduction (.weakenBind domain domain)
        (.weakenBind domain ·) (.weakenBind domain ·)
      exact finish (.bind wellFormed domain) origins declarations
    | defineChecked wellFormed formed checked evaluated =>
      have prior := earlier _ (Nat.lt_succ_self _) wellFormed
      have valid := ValidType.formed formed
      have denoted := Denotes.checked checked evaluated
      have origin := prior.introductions.check wellFormed checked valid evaluated
      have newest := origin.weakenAcross wellFormed rfl rfl (.weakenDefine valid denoted ·)
      obtain ⟨origins, declarations⟩ := extendedContextEvidence wellFormed prior rfl rfl newest
        (.weakenDefine valid denoted valid) (.weakenDefine valid denoted ·) (.weakenDefine valid denoted ·)
      exact finish (.defineChecked wellFormed formed checked evaluated) origins declarations
    | define wellFormed typed evaluated =>
      have prior := earlier _ (Nat.lt_succ_self _) wellFormed
      have valid := prior.synthesis typed
      have denoted := Denotes.synthesized typed evaluated
      have origin := prior.introductions.synthesize wellFormed typed evaluated
      have newest := origin.weakenAcross wellFormed rfl rfl (.weakenDefine valid denoted ·)
      obtain ⟨origins, declarations⟩ := extendedContextEvidence wellFormed prior rfl rfl newest
        (.weakenDefine valid denoted valid) (.weakenDefine valid denoted ·) (.weakenDefine valid denoted ·)
      exact finish (.define wellFormed typed evaluated) origins declarations

theorem _root_.Tartlet.Semantics.ValidType.dependentParts {context : SemanticContext n} {A : Value n}
    (valid : ValidType context A) (ambient : context.WellFormed) : DependentTypeParts context A :=
  (verifyContext ambient).dependent valid

/-- The dependent eliminators use the components of the exact computed
    type, including the original codomain closure and equality endpoints. -/
theorem dependentTypeValidity : DependentTypeValidity where
  piDomain := fun ambient valid => (show _ ∧ _ from valid.dependentParts ambient).1
  piFiber := fun ambient valid => (show _ ∧ _ from valid.dependentParts ambient).2
  sigmaDomain := fun ambient valid => (show _ ∧ _ from valid.dependentParts ambient).1
  sigmaFiber := fun ambient valid => (show _ ∧ _ from valid.dependentParts ambient).2
  equalityCarrier := fun ambient valid => (show _ ∧ _ from valid.dependentParts ambient).1
  equalityLeft := fun ambient valid => (show _ ∧ _ ∧ _ from valid.dependentParts ambient).2.1
  equalityRight := fun ambient valid => (show _ ∧ _ ∧ _ from valid.dependentParts ambient).2.2
  familyFiber := validFamilyFiber

theorem synthesisTypeValidity : SynthesisTypeValidity :=
  fun ambient typed => (verifyContext ambient).synthesis typed

end Tartlet.Proofs
