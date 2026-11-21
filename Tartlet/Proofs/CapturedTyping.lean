import Tartlet.Proofs.ApplicationOrigins
import Tartlet.Proofs.EvaluationTrace
import Tartlet.Proofs.ProjectionOrigins

/-!
# Typing an evaluation in captured slots

The typing derivation is in the original lexical context. The evaluator
uses the saved slots, and the type in its result is the replay of the
lexical judgment's type. Application can recover the precise types
of the two operands from this evidence.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

inductive SynthesizedInCapture (context : SemanticContext n) {slots : Nat}
    (env : Environment n slots) (term : Term slots) (value : Value n) : Value n → Prop where
  | synthesized {source : SemanticContext slots}
      (capture : StableCapture source context env)
      (fixed : Environment.Reevaluates context.values env env)
      (origins : OriginEnvironment (RuntimeOrigin context) source env)
      (typing : Synthesizes source expression term type)
      (comparisons : LocalComparisons (.synth typing))
      (typeReplay : Value.Reevaluates env type expected) (run : Evaluates env term value) :
      SynthesizedInCapture context env term value expected

theorem SynthesizedInCapture.stableOperand {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env term value type) : StableOperand context type value := by
  cases synthesized with
  | synthesized capture _ _ typing comparisons typeReplay evaluated =>
    exact capture.synthesized typing comparisons typeReplay evaluated

theorem _root_.Tartlet.Semantics.Synthesizes.stableTypeOfComparisons {context : SemanticContext n}
    (typing : Synthesizes context expression term type)
    (comparisons : LocalComparisons (.synth typing)) : StableType context type := by
  intro _ _ _ _ _ sub
  obtain ⟨_, _, _, _, member⟩ := typing.relatedEvaluation comparisons sub
  exact member.type

theorem _root_.Tartlet.Semantics.FormsType.stableTypeOfComparisons {context : SemanticContext n}
    (formation : FormsType context expression term type level)
    (comparisons : LocalComparisons (.formation formation)) : StableType context type :=
  fun sub => (formation.relatedFormation comparisons sub).typeAt sub formation.evaluates

theorem SynthesizedInCapture.fromFormation {context : SemanticContext n} {source : SemanticContext slots}
    {env : Environment n slots}
    (capture : StableCapture source context env)
    (fixed : Environment.Reevaluates context.values env env)
    (saved : OriginEnvironment (RuntimeOrigin context) source env)
    (formation : FormsType source expression term type level)
    (comparisons : LocalComparisons (.formation formation)) (run : Evaluates env term value) :
    SynthesizedInCapture context env term value (.universe level) := by
  cases formation with
  | type typing evaluated =>
    exact .synthesized capture fixed saved typing
      (comparisons.forChild (.formedType (s := typing) (ev := evaluated))) .universe run

/-- A checked synthesizing term keeps the origin of its actual value.
    The conversion transported through the capture justifies the expected type. -/
theorem CheckedInCapture.conversion {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env term value expected)
    (shape : ∀ {source : SemanticContext slots} {expression type}, Checks source expression type term →
      ∃ (actual : Value slots), Synthesizes source expression term actual ∧ Conversion.TypesAgree actual type)
    (computed : ContextComputation context)
    (origin : ∀ {actual}, SynthesizedInCapture context env term value actual → RuntimeOrigin context actual value) :
    RuntimeOrigin context expected value := by
  cases checked with
  | checked capture fixed saved typing comparisons stable typeReplay run =>
    obtain ⟨_, synthesis, agrees⟩ := shape typing
    have comparisons : LocalComparisons (.check (.conv synthesis agrees)) := comparisons
    have synthComparisons := comparisons.forChild (.convTerm (t := synthesis) (eqv := agrees))
    have actualStable : StableType _ _ := synthesis.stableTypeOfComparisons synthComparisons
    have identity := capture.atIdentity computed fixed
    obtain ⟨actual, _, _, _, _, _, _, _, actualReplay, _, _, _⟩ :=
      synthesis.relatedEvaluation synthComparisons identity
    have cast : DiagonalTypeComparison context context _ expected :=
      capture.compareTypes actualStable stable (comparisons.conversion (typed := synthesis) (agrees := agrees)
        actualStable stable) actualReplay typeReplay
    exact .converted (origin (.synthesized capture fixed saved synthesis synthComparisons actualReplay run))
      (capture.interpretType actualStable actualReplay) (capture.interpretType stable typeReplay) cast

theorem CheckedInCapture.lambda {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env (.lam body) (.lam (.syntax env body)) expected) :
    RuntimeOrigin context expected (.lam (.syntax env body)) := by
  cases checked with
  | checked capture fixed saved typing comparisons stable typeReplay _ =>
    cases typing with
    | conv synthesis => cases synthesis
    | lam opened typedBody =>
      cases typeReplay with
      | pi domain codomain =>
        exact .lambda (.checked capture fixed saved stable (.pi domain codomain) opened typedBody
          (comparisons.forChild (.lambdaBody (opened := opened) (t := typedBody))))

theorem SynthesizedInCapture.annotationBody {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.the annotation term) value expected)
    (run : Evaluates env term value) : CheckedInCapture context env term value expected := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | ann formed checked =>
      exact .checked capture fixed saved checked
        (comparisons.forChild (.annBody (A := formed) (t := checked)))
        (formed.stableTypeOfComparisons (comparisons.forChild (.annType (A := formed) (t := checked)))) typeReplay run

theorem SynthesizedInCapture.variable {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.var slot) (env.lookup slot) expected) :
    RuntimeOrigin context expected (env.lookup slot) := by
  cases synthesized with
  | synthesized _ _ saved typing _ typeReplay _ =>
    cases typing
    exact saved typeReplay

/-- The argument evaluation in the saved slots replays the one used by the
    typing rule. The related family then computes the result type at that
    argument, and determinism identifies it with the replayed result type. -/
theorem SynthesizedInCapture.applicationOperands {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.app functionTerm argumentTerm) value expected)
    (functionRun : Evaluates env functionTerm f) (argumentRun : Evaluates env argumentTerm a)
    (computed : ContextComputation context) :
    ∃ domain codomain,
      SynthesizedInCapture context env functionTerm f (.pi domain codomain) ∧
      CheckedInCapture context env argumentTerm a domain ∧
      AppliesClosure codomain a expected := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | app function argument oldArgument oldFiber =>
      have fnComparisons := comparisons.forChild
        (.appFunction (f := function) (a := argument) (ev := oldArgument) (app := oldFiber))
      have argComparisons := comparisons.forChild
        (.appArgument (f := function) (a := argument) (ev := oldArgument) (app := oldFiber))
      have identity := capture.atIdentity computed fixed
      obtain ⟨_, _, _, _, _, _, _, _, fnType, fnTypeRight, interpreted, _functions⟩ :=
        function.relatedEvaluation fnComparisons identity
      cases fnType.deterministic fnTypeRight
      cases fnType with
      | pi domainReplay closureReplay =>
        cases interpreted with
        | pi domain _fibers =>
          rename_i family
          have domainStable : StableType _ _ :=
            StableType.piDomain (function.stableTypeOfComparisons fnComparisons)
          obtain ⟨_, _, leftArg, rightArg, argMember⟩ := argument.relatedEvaluation argComparisons identity
            ⟨_, _, _, _, domainReplay, domainReplay, domain⟩
          cases argumentRun.deterministic leftArg
          cases argumentRun.deterministic rightArg
          have args := argMember.member domainReplay domainReplay domain
          have applied := family.leftApplies args
          rw [Closure.rename_id] at applied
          have result := oldFiber.reevaluates applied (.lam closureReplay)
            (oldArgument.reevaluates argumentRun capture.original)
          cases typeReplay.deterministic result
          exact ⟨_, _, .synthesized capture fixed saved function fnComparisons (.pi domainReplay closureReplay) functionRun,
            .checked capture fixed saved argument argComparisons domainStable domainReplay argumentRun, applied⟩

/-- The three calls below an application supply the origins of the
    function, argument, and result. A β call can use the same theorem on
    the evaluation of its body, which is earlier in the execution trace. -/
theorem SynthesizedInCapture.application {context : SemanticContext n} {env : Environment n slots}
    {f a value B : Value n}
    (synthesized : SynthesizedInCapture context env (.app functionTerm argumentTerm) value B)
    (functionRun : Evaluates env functionTerm f) (argumentRun : Evaluates env argumentTerm a)
    (applied : Applies f a value) (computed : ContextComputation context)
    (functionOrigin : ∀ {type}, SynthesizedInCapture context env functionTerm f type → RuntimeOrigin context type f)
    (argumentOrigin : ∀ {type}, CheckedInCapture context env argumentTerm a type → RuntimeOrigin context type a)
    (bodyOrigin : ∀ {otherSlots} {saved : Environment n otherSlots} {body type}
      {bodyRun : Evaluates (saved.extend a) body value},
      EvaluationTrace.Child (.term bodyRun) (.application applied) →
      CheckedInCapture context (saved.extend a) body value type → RuntimeOrigin context type value) :
    RuntimeOrigin context B value := by
  obtain ⟨A, C, function, argument, fiber⟩ :=
    synthesized.applicationOperands functionRun argumentRun computed
  have fnOrigin := functionOrigin function
  have argOrigin := argumentOrigin argument
  have fnStable : StableType context (.pi A C) := StableOperand.type function.stableOperand
  have argStable : StableOperand context A a := argument.stableOperand
  have argReplay : Value.Reevaluates context.values a a := by
    cases argument with
    | checked _ fixed _ _ _ _ _ _ => exact argumentRun.reevaluates argumentRun fixed
  cases applied with
  | beta run =>
    exact fnOrigin.betaApplication fnStable argStable argOrigin argReplay computed fiber run
      (bodyOrigin (.betaBody (body := run)))
  | neutral storedFiber =>
    exact fnOrigin.blockedApplication fnStable argStable argOrigin argReplay fiber storedFiber

theorem CheckedInCapture.successor {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env (.add1 term) (.add1 k) type)
    (run : Evaluates env term k)
    (origin : ∀ {expected}, CheckedInCapture context env term k expected → RuntimeOrigin context expected k) :
    RuntimeOrigin context type (.add1 k) := by
  cases checked with
  | checked capture fixed saved typing comparisons stable typeReplay _ =>
    cases typing with
    | conv synthesis => cases synthesis
    | add1 predecessor =>
      cases typeReplay
      exact .successor (origin (.checked capture fixed saved predecessor
        (comparisons.forChild (.successor (t := predecessor))) stable .nat run))

theorem SynthesizedInCapture.piCode {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.pi domain body) (.pi A (.syntax env body)) expected)
    (run : Evaluates env domain A)
    (origin : ∀ {type}, SynthesizedInCapture context env domain A type → RuntimeOrigin context type A) :
    RuntimeOrigin context expected (.pi A (.syntax env body)) := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | pi domainWellFormed codomain =>
      cases typeReplay
      have knownDomain := comparisons.forChild (.piDomain (A := domainWellFormed) (B := codomain))
      have knownCodomain := comparisons.forChild (.piCodomain (A := domainWellFormed) (B := codomain))
      have evaluated := SynthesizedInCapture.fromFormation capture fixed saved domainWellFormed knownDomain run
      exact .piCode evaluated.stableOperand (origin evaluated)
        (.formed capture fixed saved (domainWellFormed.stableTypeOfComparisons knownDomain)
          (domainWellFormed.evaluates.reevaluates run capture.original) codomain knownCodomain)

theorem SynthesizedInCapture.sigmaCode {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.sigma domain body) (.sigma A (.syntax env body)) expected)
    (run : Evaluates env domain A)
    (origin : ∀ {type}, SynthesizedInCapture context env domain A type → RuntimeOrigin context type A) :
    RuntimeOrigin context expected (.sigma A (.syntax env body)) := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | sigma domainWellFormed codomain =>
      cases typeReplay
      have knownDomain := comparisons.forChild (.sigmaDomain (A := domainWellFormed) (B := codomain))
      have knownCodomain := comparisons.forChild (.sigmaCodomain (A := domainWellFormed) (B := codomain))
      have evaluated := SynthesizedInCapture.fromFormation capture fixed saved domainWellFormed knownDomain run
      exact .sigmaCode evaluated.stableOperand (origin evaluated)
        (.formed capture fixed saved (domainWellFormed.stableTypeOfComparisons knownDomain)
          (domainWellFormed.evaluates.reevaluates run capture.original) codomain knownCodomain)

theorem SynthesizedInCapture.equalityCode {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.eq carrier left right) (.eq A a b) expected)
    (carrierRun : Evaluates env carrier A) (leftRun : Evaluates env left a) (rightRun : Evaluates env right b)
    (carrierOrigin : ∀ {type}, SynthesizedInCapture context env carrier A type → RuntimeOrigin context type A)
    (leftOrigin : ∀ {type}, CheckedInCapture context env left a type → RuntimeOrigin context type a)
    (rightOrigin : ∀ {type}, CheckedInCapture context env right b type → RuntimeOrigin context type b) :
    RuntimeOrigin context expected (.eq A a b) := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | eq formed first last =>
      cases typeReplay
      have knownCarrier := comparisons.forChild (.eqCarrier (A := formed) (a := first) (b := last))
      have knownLeft := comparisons.forChild (.eqLeft (A := formed) (a := first) (b := last))
      have knownRight := comparisons.forChild (.eqRight (A := formed) (a := first) (b := last))
      have carrierEvaluation := SynthesizedInCapture.fromFormation capture fixed saved formed knownCarrier carrierRun
      have stable : StableType _ _ := formed.stableTypeOfComparisons knownCarrier
      have carrierReplay := formed.evaluates.reevaluates carrierRun capture.original
      exact .equalityCode carrierEvaluation.stableOperand (carrierOrigin carrierEvaluation)
        (leftOrigin (.checked capture fixed saved first knownLeft stable carrierReplay leftRun))
        (rightOrigin (.checked capture fixed saved last knownRight stable carrierReplay rightRun))

/-- Recover the second field's expected type by applying the replayed
    codomain to the first field in the evaluator's saved environment. -/
theorem CheckedInCapture.pair {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env (.cons first last) (.pair a b) expected)
    (firstRun : Evaluates env first a) (lastRun : Evaluates env last b) (computed : ContextComputation context)
    (firstOrigin : ∀ {type}, CheckedInCapture context env first a type → RuntimeOrigin context type a)
    (lastOrigin : ∀ {type}, CheckedInCapture context env last b type → RuntimeOrigin context type b) :
    RuntimeOrigin context expected (.pair a b) := by
  cases checked with
  | checked capture fixed saved typing comparisons stable typeReplay _ =>
    cases typing with
    | conv synthesized => cases synthesized
    | cons firstCheck firstEval actualFiber secondCheck =>
      have firstComparisons := comparisons.forChild
        (.pairHead (first := firstCheck) (ev := firstEval) (app := actualFiber) (tail := secondCheck))
      have secondComparisons := comparisons.forChild
        (.pairTail (first := firstCheck) (ev := firstEval) (app := actualFiber) (tail := secondCheck))
      have identity := capture.atIdentity computed fixed
      obtain ⟨_, _, _, _, left, right, model⟩ := stable identity
      cases typeReplay.deterministic left
      cases typeReplay.deterministic right
      cases typeReplay with
      | sigma domainReplay closureReplay =>
        cases model with
        | sigma domain _fibers =>
          rename_i family
          have domainStable : StableType _ _ := StableType.sigmaDomain stable
          obtain ⟨_, _, leftEval, rightEval, membership⟩ := firstCheck.relatedEvaluation firstComparisons
            identity ⟨_, _, _, _, domainReplay, domainReplay, domain⟩
          cases firstRun.deterministic leftEval
          cases firstRun.deterministic rightEval
          have args := membership.member domainReplay domainReplay domain
          have applied := family.leftApplies args
          rw [Closure.rename_id] at applied
          have actualArg := firstEval.reevaluates firstRun capture.original
          have resultReplay := actualFiber.reevaluates applied (.lam closureReplay) actualArg
          exact .pair (capture.interpretType stable (.sigma domainReplay closureReplay)) applied
            (firstOrigin (.checked capture fixed saved firstCheck firstComparisons domainStable domainReplay firstRun))
            (lastOrigin (.checked capture fixed saved secondCheck secondComparisons (fun sub => by
              obtain ⟨_, _, lhs, rhs, member⟩ :=
                firstCheck.relatedEvaluation firstComparisons sub (domainStable sub)
              exact (stable sub).sigmaFiber ⟨_, _, firstEval.reevaluates lhs sub.leftReevaluation,
                firstEval.reevaluates rhs sub.rightReevaluation, member⟩ actualFiber) resultReplay lastRun))

theorem CheckedInCapture.reflexivity {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env .same .same expected) : RuntimeOrigin context expected .same := by
  cases checked with
  | checked capture _ _ typing comparisons stable typeReplay _ =>
    cases typing with
    | conv synthesis => cases synthesis
    | same agrees =>
      cases typeReplay with
      | eq carrier start finish =>
        apply RuntimeOrigin.same
        intro _ _ _ _ _ _ _ _ sub _ typeLeft typeRight valueLeft valueRight
        obtain ⟨_, _, atLeft, atRight, source⟩ := capture.replay sub
        cases atLeft.deterministic atRight
        obtain ⟨⟨_, _, leftEnd, _, leftMember⟩, ⟨_, _, rightEnd, _, rightMember⟩⟩ :=
          (stable source).equalityOperands
        obtain ⟨_, _, relation, level, carrierLeft, carrierRight, model, first⟩ := leftMember
        have last := rightMember.member carrierLeft carrierRight model
        have equal := comparisons.endpoints (agrees := agrees) .root source
          carrierLeft carrierRight leftEnd rightEnd model first last
        cases (carrier.factor carrierLeft atLeft).deterministic typeLeft
        cases (carrier.factor carrierRight atLeft).deterministic typeRight
        cases (start.factor leftEnd atLeft).deterministic valueLeft
        cases (finish.factor rightEnd atLeft).deterministic valueRight
        exact ⟨relation, level, model, equal⟩

theorem SynthesizedInCapture.absurdElimination {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.indAbsurd target type level)
      (.neutral A (.indAbsurd head ⟨.universe level, A⟩ level)) expected)
    (targetRun : Evaluates env target (.neutral .absurd head)) (typeRun : Evaluates env type A)
    (targetOrigin : ∀ {T}, CheckedInCapture context env target (.neutral .absurd head) T →
      RuntimeOrigin context T (.neutral .absurd head))
    (typeOrigin : ∀ {T}, SynthesizedInCapture context env type A T → RuntimeOrigin context T A) :
    RuntimeOrigin context expected (.neutral A (.indAbsurd head ⟨.universe level, A⟩ level)) := by
  have output : StableOperand context expected (.neutral A (.indAbsurd head ⟨.universe level, A⟩ level)) :=
    synthesized.stableOperand
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | indAbsurd proof formed =>
      have knownProof := comparisons.forChild (.indAbsurdTarget (p := proof) (A := formed))
      have knownType := comparisons.forChild (.indAbsurdType (p := proof) (A := formed))
      cases typeReplay.deterministic (formed.evaluates.reevaluates typeRun capture.original)
      have target : CheckedInCapture context env _ (.neutral .absurd head) .absurd :=
        .checked capture fixed saved proof knownProof (fun _ => RelatedTypeAt.absurd) .absurd targetRun
      have code := SynthesizedInCapture.fromFormation capture fixed saved formed knownType typeRun
      obtain ⟨targetSpine, _, _, headOrigin⟩ := (targetOrigin target).neutralView
      have codeReplay := typeRun.reevaluates typeRun fixed
      have run := Evaluates.indAbsurd level targetRun typeRun
      exact .neutral (.indAbsurd targetSpine.spine target.stableOperand code.stableOperand) output
        ⟨codeReplay, run.reevaluates run fixed⟩ (.indAbsurd headOrigin (typeOrigin code) ⟨.universe, codeReplay⟩)

theorem SynthesizedInCapture.firstProjection {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.car term) value expected)
    (pairRun : Evaluates env term p) (projected : ProjectsFirst p value)
    (computed : ContextComputation context)
    (origin : ∀ {type}, SynthesizedInCapture context env term p type → RuntimeOrigin context type p) :
    RuntimeOrigin context expected value := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | car pair =>
      have pairComparisons := comparisons.forChild (.carPair (p := pair))
      obtain ⟨_, _, _, _, _, _, _, _, pairType, _, _, _⟩ :=
        pair.relatedEvaluation pairComparisons (capture.atIdentity computed fixed)
      cases pairType with
      | sigma domainReplay closureReplay =>
        cases typeReplay.deterministic domainReplay
        have typed := SynthesizedInCapture.synthesized capture fixed saved pair pairComparisons
          (.sigma domainReplay closureReplay) pairRun
        exact (origin typed).projectFirst (StableOperand.type typed.stableOperand) projected

theorem SynthesizedInCapture.secondProjection {context : SemanticContext n} {env : Environment n slots}
    (synthesized : SynthesizedInCapture context env (.cdr term) value expected)
    (pairRun : Evaluates env term p) (projected : ProjectsSecond p value)
    (computed : ContextComputation context)
    (origin : ∀ {type}, SynthesizedInCapture context env term p type → RuntimeOrigin context type p) :
    RuntimeOrigin context expected value := by
  cases synthesized with
  | synthesized capture fixed saved typing comparisons typeReplay _ =>
    cases typing with
    | cdr pair original originalFirst originalFiber =>
      have pairComparisons := comparisons.forChild
        (.cdrPair (p := pair) (ev := original) (first := originalFirst) (app := originalFiber))
      obtain ⟨_, _, left, right, _, _, _, _, pairType, rightType, interpreted, pairMember⟩ :=
        pair.relatedEvaluation pairComparisons (capture.atIdentity computed fixed)
      cases pairRun.deterministic left
      cases pairRun.deterministic right
      cases pairType.deterministic rightType
      cases pairType with
      | sigma domainReplay closureReplay =>
        cases interpreted with
        | sigma domain _fibers =>
          rename_i family
          obtain ⟨_, _, first, _, members, _, _, _, _, _⟩ := RelatedCandidate.sigma_project pairMember
          have applied := family.leftApplies members
          rw [Closure.rename_id] at applied
          have argReplay := originalFirst.reevaluates first (original.reevaluates pairRun capture.original)
          cases typeReplay.deterministic (originalFiber.reevaluates applied (.lam closureReplay) argReplay)
          have typed := SynthesizedInCapture.synthesized capture fixed saved pair pairComparisons
            (.sigma domainReplay closureReplay) pairRun
          exact (origin typed).projectSecond typed.stableOperand first applied projected

end Tartlet.Proofs
