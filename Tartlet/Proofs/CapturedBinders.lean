import Tartlet.Proofs.DenotationConversion
import Tartlet.Proofs.InstantiatedValidity
import Tartlet.Proofs.LexicalReevaluation

/-!
# Forming a declaration for a captured argument

A closure body may have been checked with a semantic domain that has
no chosen declaration term. Re-forming that domain provides a
syntactic declaration for the captured telescope. Conversion admits
the same argument into the new slot without changing its value.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem Instantiates.reformedType {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) :
    ∃ expression term E level A B, FormsType lexical expression term E level ∧
      TrackedType lexical E ∧ DiagonalTypeComparison lexical lexical D E ∧
      Value.Reevaluates env D A ∧ Evaluates env term B ∧ Conversion.TypesAgree A B := by
  have tracked := wellFormed.tracked
  obtain ⟨_, quoted⟩ := expected.readsType tracked.computed
  obtain ⟨E, _, _, reformed, agrees⟩ := quoted.reforms (AlignedContexts.refl tracked) expected
  have revised := ((TypingDerivation.formation reformed).verified tracked).output.asType
  have comparable : DiagonalTypeComparison lexical lexical D E :=
    TrackedType.compare tracked.computed expected revised agrees
  obtain ⟨_, evaluated⟩ := reformed.evaluatesInInstantiation wellFormed captured ambient
  obtain ⟨_, _, replayed, compared, agreement⟩ :=
    captured.replayAgreement wellFormed ambient expected.stable revised.stable comparable
  have replay := reformed.evaluates.reevaluates evaluated (captured.realizesValues wellFormed)
  cases compared.deterministic replay
  exact ⟨_, _, _, _, _, _, reformed, revised, comparable, replayed, evaluated, agreement⟩

/-- A checked argument can be justified at a convertible, formed code
    without rebuilding the argument's value. This works even before
    exact formation of its original expected type is known. -/
theorem _root_.Tartlet.Semantics.Checks.denotesInReformedInstantiation {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots} {a : Value n}
    (checked : Checks lexical expression D term) (evaluated : Evaluates env term a)
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) (support : D.Supported lexical.Reflected) :
    ∃ A B, Value.Reevaluates env D A ∧ Conversion.TypesAgree A B ∧ ValidType context B ∧ Denotes context B a := by
  obtain ⟨_, _, _, _, _, _, reformed, revised, comparable, replayed, ran, agrees⟩ :=
    Instantiates.reformedType captured wellFormed ambient expected
  have tracked := wellFormed.tracked
  have rechecked := checked.retarget (TypingContextComparison.refl tracked) expected support revised
    (reformed.evaluates.supported tracked.valueSupport) comparable
  exact ⟨_, _, replayed, agrees, .instantiated wellFormed captured reformed ran,
    .instantiated wellFormed captured reformed rechecked ran evaluated⟩

/-- If the replayed expected type has an exact validity witness, the
    computed operand is denoted at that exact type too. -/
theorem _root_.Tartlet.Semantics.Checks.denotesAtReplay {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots} {A a : Value n}
    (checked : Checks lexical expression D term) (evaluated : Evaluates env term a)
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (replayed : Value.Reevaluates env D A) (valid : ValidType context A) : Denotes context A a := by
  obtain ⟨_, _, origin, agrees, reformed, denoted⟩ :=
    checked.denotesInReformedInstantiation evaluated captured wellFormed ambient expected support
  cases replayed.deterministic origin
  obtain ⟨_, inferred⟩ := reformed.denotesUniverse
  obtain ⟨_, supplied⟩ := valid.denotesUniverse
  exact Denotes.convert inferred supplied agrees.symm denoted

theorem _root_.Tartlet.Semantics.Checks.validAtReplayedUniverse {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots} {A : Value n}
    (checked : Checks lexical expression D term) (evaluated : Evaluates env term A)
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (expected : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (replayed : Value.Reevaluates env D (.universe level)) : ValidType context A := by
  have sort : ValidType context (.universe level) := .formed (.type (.universe _) (.universe _))
  exact (checked.denotesAtReplay evaluated captured wellFormed ambient expected support replayed sort).validType

/-- Extend the capture using a formed declaration. The argument may
    come from any valid type convertible to the replayed domain. -/
theorem _root_.Tartlet.Semantics.Instantiates.reformBinder {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots} {A Q a : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (domain : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (replayed : Value.Reevaluates env D A) (suppliedType : ValidType context Q)
    (suppliedAgrees : Conversion.TypesAgree Q A) (argument : Denotes context Q a) :
    ∃ (term : Term slots) (E : Value slots) (revisedType : Value n),
      Context.WellFormed (.bind telescope term) (lexical.bind E) ∧
      TypingContextComparison (lexical.bind D) (lexical.bind E) ∧
      Instantiates context (.bind telescope term) (env.extend a) ∧
      Value.Reevaluates env E revisedType ∧ Conversion.TypesAgree Q revisedType := by
  obtain ⟨_, _, _, _, _, _, reformed, revised, comparable, domainReplay, evaluated, agrees⟩ :=
    Instantiates.reformedType captured wellFormed ambient domain
  cases replayed.deterministic domainReplay
  obtain ⟨_, code⟩ := suppliedType.denotesUniverse
  have sort := reformed.denotesInInstantiation wellFormed captured evaluated
  have supplied := Denotes.convert code sort (suppliedAgrees.trans agrees) argument
  exact ⟨_, _, _, .bind wellFormed reformed.rechecksElaboration,
    (TypingContextComparison.refl wellFormed.tracked).bind domain support revised
      (reformed.evaluates.supported wellFormed.tracked.valueSupport) comparable,
    .bind captured evaluated supplied,
    reformed.evaluates.reevaluates evaluated (captured.realizesValues wellFormed), suppliedAgrees.trans agrees⟩

/-- A formed body may be instantiated in a closure's actual slots
    when a convertible, valid type justifies the supplied argument. -/
theorem validReformedFiber {context : SemanticContext n}
    {lexical : SemanticContext slots} {env : Environment n slots} {D : Value slots} {A Q a B : Value n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (domain : TrackedType lexical D) (support : D.Supported lexical.Reflected)
    (replayed : Value.Reevaluates env D A) (suppliedType : ValidType context Q)
    (suppliedAgrees : Conversion.TypesAgree Q A) (argument : Denotes context Q a)
    (body : FormsType (lexical.bind D) expression term type bodyLevel)
    (applied : AppliesClosure (.syntax env term) a B) :
    InstantiatedFormation context term B bodyLevel := by
  obtain ⟨_, _, _, lexical, comparison, supplied, _, _⟩ :=
    captured.reformBinder wellFormed ambient domain support replayed suppliedType suppliedAgrees argument
  obtain ⟨_, retyped, _⟩ := body.retarget comparison
  cases applied with
  | beta evaluated => exact ⟨_, _, _, _, _, lexical, supplied, retyped, evaluated⟩

end Tartlet.Proofs
