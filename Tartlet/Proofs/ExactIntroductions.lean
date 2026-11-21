import Tartlet.Proofs.ExactProjection

/-!
# Introductions in an exact evaluation

A computed dependent code retains the formation of its introduction.
A lambda retains the typing of its body and the origins of its saved
slots. A pair retains the origins of both fields at the types used to
check it. Conversion preserves this evidence and records the agreement
between the original and requested types.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def OrdinaryValue : Value n → Prop
  | .pi .. | .sigma .. | .eq .. | .lam _ | .pair .. => False
  | _ => True

inductive IntroductionOrigin (context : SemanticContext n) : Value n → Value n → Prop where
  | ordinary : OrdinaryValue a → IntroductionOrigin context A a
  | pi : InstantiatedFormation context (.pi domain codomain) (.pi D C) level →
      IntroductionOrigin context A (.pi D C)
  | sigma : InstantiatedFormation context (.sigma domain codomain) (.sigma D C) level →
      IntroductionOrigin context A (.sigma D C)
  | equality : InstantiatedFormation context (.eq carrier first last) (.eq D a b) level →
      IntroductionOrigin context A (.eq D a b)
  | lambda {env : Environment n slots} {source : SemanticContext slots}
      (wellFormed : Context.WellFormed telescope source)
      (captured : Instantiates context telescope env)
      (origins : OriginEnvironment (IntroductionOrigin context) source env)
      (checked : TrackedCheck source expression (.pi D C) (.lam body))
      (domain : Value.Reevaluates env D A) (codomain : Closure.Reevaluates env C E)
      (type : ComparableType context (.pi A E)) :
      IntroductionOrigin context (.pi A E) (.lam (.syntax env body))
  | pair (type : ComparableType context (.sigma A C))
      (headStable : StableOperand context A a) (headReplay : Value.Reevaluates context.values a a)
      (opened : AppliesClosure C a B)
      (first : IntroductionOrigin context A a) (last : IntroductionOrigin context B b) :
      IntroductionOrigin context (.sigma A C) (.pair a b)
  | converted (origin : IntroductionOrigin context A a) (agrees : Conversion.TypesAgree A B) :
      IntroductionOrigin context B a

private theorem ComparableType.agreesWithSelf {context : SemanticContext n} {A : Value n}
    (type : ComparableType context A) (computed : ContextComputation context) :
    Conversion.TypesAgree A A :=
  DiagonalTypeComparison.typesAgreeAtIdentity (DiagonalTypeComparison.identical type.stable)
    type.replay type.replay computed

def IntroductionOrigin.View (context : SemanticContext n) (A : Value n) : Value n → Prop
  | .pi D C =>
    ∃ (slots : Nat) (domain : Term slots) (body : Term (slots + 1)) (level : Nat),
      InstantiatedFormation context (.pi domain body) (.pi D C) level
  | .sigma D C =>
    ∃ (slots : Nat) (domain : Term slots) (body : Term (slots + 1)) (level : Nat),
      InstantiatedFormation context (.sigma domain body) (.sigma D C) level
  | .eq D a b =>
    ∃ (slots : Nat) (carrier first last : Term slots) (level : Nat),
      InstantiatedFormation context (.eq carrier first last) (.eq D a b) level
  | .lam (.syntax (m := slots) env body) =>
    ∃ (telescope : Context slots) (source : SemanticContext slots) (expression : Expr slots)
      (D : Value slots) (C : Closure slots) (B : Value n) (E : Closure n),
      Context.WellFormed telescope source ∧ Instantiates context telescope env ∧
      OriginEnvironment (IntroductionOrigin context) source env ∧
      TrackedCheck source expression (.pi D C) (.lam body) ∧
      Value.Reevaluates env D B ∧ Closure.Reevaluates env C E ∧
      ComparableType context (.pi B E) ∧ Conversion.TypesAgree (.pi B E) A
  | .pair a b =>
    ∃ D C B, ComparableType context (.sigma D C) ∧ Conversion.TypesAgree (.sigma D C) A ∧
      StableOperand context D a ∧ Value.Reevaluates context.values a a ∧ AppliesClosure C a B ∧
      IntroductionOrigin context D a ∧ IntroductionOrigin context B b
  | _ => True

private theorem IntroductionOrigin.View.convert {context : SemanticContext n} {A B a : Value n}
    (origin : IntroductionOrigin.View context A a) (agrees : Conversion.TypesAgree A B) :
    IntroductionOrigin.View context B a := by
  cases a with
  | lam closure =>
    cases closure
    obtain ⟨_, _, _, _, _, _, _, lexical, captured, origins, checked, domain, codomain, type, original⟩ := origin
    exact ⟨_, _, _, _, _, _, _, lexical, captured, origins, checked, domain, codomain, type, original.trans agrees⟩
  | pair _ _ =>
    obtain ⟨_, _, _, type, original, stable, replay, fiber, first, last⟩ := origin
    exact ⟨_, _, _, type, original.trans agrees, stable, replay, fiber, first, last⟩
  | _ => exact origin

theorem IntroductionOrigin.view {context : SemanticContext n} {A a : Value n}
    (origin : IntroductionOrigin context A a) (computed : ContextComputation context) :
    IntroductionOrigin.View context A a :=
  match origin with
  | .ordinary ordinaryProof => by cases a <;> first | exact True.intro | exact ordinaryProof.elim
  | .pi formed => ⟨_, _, _, _, formed⟩
  | .sigma formed => ⟨_, _, _, _, formed⟩
  | .equality formed => ⟨_, _, _, _, _, formed⟩
  | .lambda lexical captured origins checked domain codomain type =>
    ⟨_, _, _, _, _, _, _, lexical, captured, origins, checked, domain, codomain, type, type.agreesWithSelf computed⟩
  | .pair type stable replay fiber first last =>
    ⟨_, _, _, type, type.agreesWithSelf computed, stable, replay, fiber, first, last⟩
  | .converted prior agrees => (prior.view computed).convert agrees
termination_by structural origin

structure IntroductionCapture (context : SemanticContext n) (telescope : Context slots)
    (source : SemanticContext slots) (env : Environment n slots) : Prop where
  lexical : Context.WellFormed telescope source
  instantiates : Instantiates context telescope env
  origins : OriginEnvironment (IntroductionOrigin context) source env

def CheckingIntroductions (context : SemanticContext n) (env : Environment n slots)
    (term : Term slots) (value : Value n) : Prop :=
  ∀ {telescope source expression expected A}, IntroductionCapture context telescope source env →
    TrackedCheck source expression expected term → Value.Reevaluates env expected A →
    IntroductionOrigin context A value

def SynthesisIntroductions (context : SemanticContext n) (env : Environment n slots)
    (term : Term slots) (value : Value n) : Prop :=
  ∀ {telescope source expression expected A}, IntroductionCapture context telescope source env →
    Synthesizes source expression term expected → Value.Reevaluates env expected A →
    IntroductionOrigin context A value

structure TermIntroductions (context : SemanticContext n) (env : Environment n slots)
    (term : Term slots) (value : Value n) : Prop where
  check : CheckingIntroductions context env term value
  synthesize : SynthesisIntroductions context env term value

structure IntroductionArgument (context : SemanticContext n) (A a : Value n) : Prop where
  origin : IntroductionOrigin context A a
  stable : StableOperand context A a
  replay : Value.Reevaluates context.values a a
  reformed : ∃ B, ValidType context B ∧ Denotes context B a ∧ Conversion.TypesAgree B A

theorem IntroductionArgument.ofChecking {context : SemanticContext n} {A a : Value n}
    (origin : IntroductionOrigin context A a) (checked : InstantiatedChecking context term a A)
    (ambient : context.WellFormed) : IntroductionArgument context A a := by
  obtain ⟨stable, replay⟩ := checked.stableAtReplay ambient
  exact ⟨origin, stable, replay, checked.reformedDenotation ambient⟩

theorem IntroductionArgument.ofDenotation {context : SemanticContext n} {A a : Value n}
    (origin : IntroductionOrigin context A a) (valid : ValidType context A) (denotes : Denotes context A a)
    (ambient : context.WellFormed) : IntroductionArgument context A a := by
  have type := valid.trackedExact ambient
  have tracked := denotes.trackedExact ambient type (valid.supported ambient.trackedExact.valueSupport)
  exact ⟨origin, tracked.stable, tracked.valueReplay,
    ⟨_, valid, denotes, type.comparable.agreesWithSelf ambient.trackedExact.computed⟩⟩

/-- The actual beta call uses the lambda's original typing. Re-forming
    its domain admits the caller's argument and extends the origins of
    the original saved slots with that argument's origin. -/
theorem IntroductionOrigin.apply {context : SemanticContext n} {A a f resultType result : Value n}
    {C : Closure n} (fn : IntroductionOrigin context (.pi A C) f)
    (caller : ComparableType context (.pi A C)) (ambient : context.WellFormed)
    (argument : IntroductionArgument context A a) (fiber : AppliesClosure C a resultType)
    (applied : Applies f a result)
    (bodyIntro : ∀ {slots} {env : Environment n slots} {term}
      {run : Evaluates (env.extend a) term result},
      EvaluationTrace.Child (.term run) (.application applied) →
      CheckingIntroductions context (env.extend a) term result) :
    IntroductionOrigin context resultType result := by
  cases applied with
  | neutral => exact .ordinary trivial
  | beta run =>
    have computed := ambient.trackedExact.computed
    obtain ⟨_, _, _, _, _, _, _, lexical, captured, origins, typed, domainReplay, closureReplay,
      stored, typeAgrees⟩ := fn.view computed
    obtain ⟨_, openedStored, callerAgrees⟩ :=
      caller.piFibers stored typeAgrees.symm computed argument.stable argument.replay fiber
    obtain ⟨_, suppliedValid, supplied, suppliedAgrees⟩ := argument.reformed
    obtain ⟨checking, expected, support⟩ := typed
    cases checking with
    | conv impossible _ => cases impossible
    | lam opened checked =>
      obtain ⟨_, domain, _, _⟩ := expected.piParts
      obtain ⟨_, bodyType, bodySupport⟩ := lexical.tracked.openPiInput expected support opened
      have argumentType := suppliedAgrees.trans typeAgrees.symm.piDomains
      obtain ⟨_, _, _, extended, contexts, instantiated, revisedDomain, suppliedToDomain⟩ :=
        captured.reformBinder lexical ambient domain support.1 domainReplay suppliedValid argumentType supplied
      have atDomain := argument.origin.converted (suppliedAgrees.symm.trans suppliedToDomain)
      have extendedCapture : IntroductionCapture context _ _ _ :=
        ⟨extended, instantiated, origins.bind revisedDomain atDomain⟩
      obtain ⟨_, _, _, _, _, rechecked, expected, support, agrees⟩ :=
        contexts.reformCheck bodyType bodySupport checked
      obtain ⟨_, _, original, revised, agreement⟩ :=
        contexts.replayAgreement instantiated extended ambient bodyType.stable expected.stable agrees
      have actual := opened.reevaluates openedStored (.lam (closureReplay.underExtension a)) (.neutral (.var 0))
      cases original.deterministic actual
      exact .converted (bodyIntro (.betaBody (body := run)) extendedCapture ⟨rechecked, expected, support⟩ revised)
        (callerAgrees.trans agreement).symm

theorem IntroductionOrigin.projectFirst {context : SemanticContext n} {A p value : Value n}
    (pair : IntroductionOrigin context (.sigma A C) p) (computed : ContextComputation context)
    (projected : ProjectsFirst p value) : IntroductionOrigin context A value := by
  cases projected with
  | neutral => exact .ordinary trivial
  | pair =>
    obtain ⟨_, _, _, _, agrees, _, _, _, first, _⟩ := pair.view computed
    exact .converted first agrees.sigmaDomains

theorem IntroductionOrigin.projectSecond {context : SemanticContext n} {A p a B value : Value n}
    (pair : IntroductionOrigin context (.sigma A C) p) (caller : ComparableType context (.sigma A C))
    (computed : ContextComputation context) (first : ProjectsFirst p a)
    (fiber : AppliesClosure C a B) (projected : ProjectsSecond p value) : IntroductionOrigin context B value := by
  cases projected with
  | neutral => exact .ordinary trivial
  | pair =>
    cases first
    obtain ⟨_, _, _, stored, types, stable, replay, opened, _, last⟩ := pair.view computed
    obtain ⟨_, atCaller, agrees⟩ := stored.sigmaFibers caller types computed stable replay opened
    cases fiber.deterministic atCaller
    exact .converted last agrees

private theorem ComparableType.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A extraType : Value n} {extraValue : Value (n + 1)}
    (typed : ComparableType context A) (computed : ContextComputation context)
    (types : extended.types = context.types.weaken.extend extraType.weaken)
    (values : extended.values = context.values.weaken.extend extraValue) :
    ComparableType extended A.weaken := by
  obtain ⟨_, formed, agreement⟩ := typed.formed
  refine ⟨StableType.weakenAcross typed.stable types values, ?_,
    ⟨_, formed.weakenAcross computed types values, DiagonalTypeComparison.weakenAcross agreement types values⟩⟩
  rw [values]
  exact typed.replay.extendScope extraValue

theorem IntroductionOrigin.weakenAcross {context : SemanticContext n} {extended : SemanticContext (n + 1)}
    {A a addedType : Value n} {added : Value (n + 1)}
    (origin : IntroductionOrigin context A a) (ambient : context.WellFormed)
    (types : extended.types = context.types.weaken.extend addedType.weaken)
    (values : extended.values = context.values.weaken.extend added)
    (move : ∀ {B b}, Denotes context B b → Denotes extended B.weaken b.weaken) :
    IntroductionOrigin extended A.weaken a.weaken := by
  have computed := ambient.trackedExact.computed
  refine IntroductionOrigin.rec (motive := fun A a _ => IntroductionOrigin extended A.weaken a.weaken)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ origin
  · intro value _ ordinary
    apply IntroductionOrigin.ordinary
    cases value <;> exact ordinary
  · intro _ _ _ _ _ _ _ formed
    exact .pi (formed.renameAmbient Fin.succ move)
  · intro _ _ _ _ _ _ _ formed
    exact .sigma (formed.renameAmbient Fin.succ move)
  · intro _ _ _ _ _ _ _ _ _ formed
    exact .equality (formed.renameAmbient Fin.succ move)
  · intro _ _ _ _ _ _ _ _ env _ lexical captured _ checked domain closure typed savedOrigins
    have saved := captured.trackedExact lexical ambient
    have instantiated := saved.capture.atIdentity computed saved.replay
    refine .lambda lexical (captured.renameAmbient Fin.succ move) ?_ checked
      (Value.Reevaluates.renameTarget domain Fin.succ) (Closure.Reevaluates.renameTarget closure Fin.succ)
      (typed.weakenAcross computed types values)
    intro slot _ replay
    obtain ⟨_, _, _, _, original, _, _, _⟩ := instantiated.lookup slot
    cases replay.deterministic (Value.Reevaluates.renameTarget original Fin.succ)
    simpa only [Environment.lookup_rename, Value.weaken] using savedOrigins original
  · intro _ _ _ _ _ typed stable replay fiber _ _ first last
    refine .pair (typed.weakenAcross computed types values) (StableOperand.weakenAcross stable types values)
      ?_ (fiber.rename Fin.succ) first last
    rw [values]
    exact replay.extendScope added
  · intro _ _ _ _ agrees earlier
    exact .converted earlier (agrees.rename Fin.succ)

end Tartlet.Proofs
