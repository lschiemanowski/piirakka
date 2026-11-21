import Tartlet.Proofs.RuntimeOrigins

/-!
# Origins of application results

A β step checks the saved body in its original source context. Its
captured lexical slots are extended with the actual argument. A blocked
application instead saves the argument and the codomain computation at
the type stored by the neutral.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

/-- An actual evaluator call of a checked term in a captured context.
    The expected type is the replay of the one used by the checker. -/
inductive CheckedInCapture (context : SemanticContext n) {slots : Nat}
    (env : Environment n slots) (term : Term slots) (value : Value n) : Value n → Prop where
  | checked {source : SemanticContext slots}
      (capture : StableCapture source context env)
      (fixed : Environment.Reevaluates context.values env env)
      (origins : OriginEnvironment (RuntimeOrigin context) source env)
      (typing : Checks source expression type term)
      (comparisons : LocalComparisons (.check typing)) (stable : StableType source type)
      (typeReplay : Value.Reevaluates env type expected) (run : Evaluates env term value) :
      CheckedInCapture context env term value expected

theorem CheckedInCapture.stableOperand {context : SemanticContext n} {env : Environment n slots}
    (checked : CheckedInCapture context env term value type) : StableOperand context type value := by
  cases checked with
  | checked capture _ _ typing comparisons stable typeReplay evaluated =>
    exact capture.checked typing comparisons stable typeReplay evaluated

/-- The type used to check the body at a fresh neutral replays to the
    actual codomain applied to the argument. -/
theorem LambdaOrigin.openBody {context : SemanticContext n} {env : Environment n slots}
    (origin : LambdaOrigin context (RuntimeOrigin context) (.pi D E) (.syntax env term))
    (argument : StableOperand context D a) (argumentOrigin : RuntimeOrigin context D a)
    (argumentReplay : Value.Reevaluates context.values a a)
    (fiber : AppliesClosure E a resultType) (run : Evaluates (env.extend a) term value) :
    CheckedInCapture context (env.extend a) term value resultType := by
  cases origin with
  | checked capture fixed origins sourceStable replay opened typing comparisons =>
    cases replay with
    | pi domainReplay closureReplay =>
      have type := opened.reevaluates fiber (.lam (closureReplay.underExtension a)) (.neutral (.var 0))
      exact .checked (capture.bind (StableType.piDomain sourceStable) domainReplay argument)
        (.extend fixed argumentReplay) (origins.bind domainReplay argumentOrigin) typing comparisons
        (StableType.openPi sourceStable opened) type run

private theorem LambdaOrigin.appliesAtIdentity {context : SemanticContext n}
    (origin : LambdaOrigin context (RuntimeOrigin context) (.pi D E) closure)
    (computed : ContextComputation context) (argument : StableOperand context D a)
    (argumentReplay : Value.Reevaluates context.values a a) :
    ∃ result, AppliesClosure E a result := by
  cases origin with
  | checked capture fixed _ stable replay _ _ _ =>
    have atIdentity := replay.factor replay fixed
    obtain ⟨_, _, interpreted⟩ :=
      StableType.at_replay (capture.interpretType stable replay) computed atIdentity
    cases atIdentity with
    | pi domainReplay _ =>
      obtain ⟨_, _, domainModel, member⟩ := argument.at_replay computed domainReplay argumentReplay
      cases interpreted with
      | pi domain _fibers =>
        rename_i family
        have args := (InterpretedAt.holds_iff_shared domainModel domain (.inl rfl) id).mp member
        have applied := family.leftApplies args
        rw [Closure.rename_id] at applied
        exact ⟨_, applied⟩

/-- A blocked application stores its operand at the neutral's own
    domain. The checker may have used a convertible function type. -/
theorem RuntimeOrigin.blockedApplication {context : SemanticContext n} {head : Neutral n}
    {A D a X Y : Value n} {C E : Closure n}
    (function : RuntimeOrigin context (.pi A C) (.neutral (.pi D E) head))
    (functionType : StableType context (.pi A C))
    (argument : StableOperand context A a) (argumentOrigin : RuntimeOrigin context A a)
    (argumentReplay : Value.Reevaluates context.values a a)
    (expectedFiber : AppliesClosure C a X) (storedFiber : AppliesClosure E a Y) :
    RuntimeOrigin context X (.neutral Y (.app head ⟨D, a⟩)) := by
  obtain ⟨⟨headOrigin, storedType, cast⟩, headStable, replay, saved⟩ := function.neutralView
  have domains : DiagonalTypeComparison context context D A :=
    DiagonalTypeComparison.piDomain storedType functionType cast
  have atStored : StableOperand context D a :=
    StableOperand.convert argument (StableType.piDomain storedType) domains.symm
  have savedArgument := RuntimeOrigin.converted argumentOrigin (StableType.piDomain functionType)
    (StableType.piDomain storedType) domains.symm
  have output : StableOperand context Y (.neutral Y (.app head ⟨D, a⟩)) :=
    StableOperand.apply headStable atStored storedFiber (.neutral storedFiber)
  have fibers : DiagonalTypeComparison context context Y X :=
    DiagonalTypeComparison.piFiber storedType functionType cast atStored storedFiber expectedFiber
  have value := replay.value
  cases replay.type with
  | pi domain closure =>
    have applied := Applies.neutral (function := head) (domain := D) storedFiber
    exact .converted (.neutral (.app headOrigin headStable atStored storedFiber) output
      ⟨storedFiber.reevaluates storedFiber (.lam closure) argumentReplay,
        applied.reevaluates applied value argumentReplay⟩ (.app saved savedArgument ⟨domain, argumentReplay⟩))
      output.type (StableType.piFiber functionType argument expectedFiber) fibers

/-- Follow an executed β step to its checked body, then transfer the
    result to the codomain at which the caller uses it. -/
theorem RuntimeOrigin.betaApplication {context : SemanticContext n} {env : Environment n slots}
    {A a B value : Value n} {C : Closure n} {term : Term (slots + 1)}
    (function : RuntimeOrigin context (.pi A C) (.lam (.syntax env term)))
    (functionType : StableType context (.pi A C))
    (argument : StableOperand context A a) (argumentOrigin : RuntimeOrigin context A a)
    (argumentReplay : Value.Reevaluates context.values a a) (computed : ContextComputation context)
    (expectedFiber : AppliesClosure C a B) (run : Evaluates (env.extend a) term value)
    (bodyOrigin : ∀ {type}, CheckedInCapture context (env.extend a) term value type →
      RuntimeOrigin context type value) :
    RuntimeOrigin context B value := by
  obtain ⟨D, _, closure, storedType, cast⟩ := function.lambdaView
  have domains : DiagonalTypeComparison context context D A :=
    DiagonalTypeComparison.piDomain storedType functionType cast
  have atStored : StableOperand context D a :=
    StableOperand.convert argument (StableType.piDomain storedType) domains.symm
  have savedArgument := RuntimeOrigin.converted argumentOrigin (StableType.piDomain functionType)
    (StableType.piDomain storedType) domains.symm
  obtain ⟨original, opened⟩ := closure.appliesAtIdentity computed atStored argumentReplay
  have checked := closure.openBody atStored savedArgument argumentReplay opened run
  have fibers : DiagonalTypeComparison context context original B :=
    DiagonalTypeComparison.piFiber storedType functionType cast atStored opened expectedFiber
  exact .converted (bodyOrigin checked) (StableType.piFiber storedType atStored opened)
    (StableType.piFiber functionType argument expectedFiber) fibers

end Tartlet.Proofs
