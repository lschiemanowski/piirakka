import Tartlet.Proofs.ReplayComparison

/-!
# Exact fields of a captured pair

In a typed capture, replaying the declared Σ type identifies the
domain of the actual first field. Its membership at that domain
allows the same family to compute the actual second field's type.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem _root_.Tartlet.Semantics.Conversion.TypesAgree.sigmaDomains {A D : Value n} {C E : Closure n}
    (agreement : Conversion.TypesAgree (.sigma A C) (.sigma D E)) : Conversion.TypesAgree A D := by
  obtain ⟨_, _, first, second, same⟩ := agreement
  cases first with
  | sigma left _ _ =>
    cases second with
    | sigma right _ _ => exact ⟨_, _, left, right, same.1⟩

theorem _root_.Tartlet.Semantics.Instantiates.pairReplay {context : SemanticContext n}
    {env : Environment n slots} {lexical : SemanticContext slots} {a A : Value n}
    {D : Value slots} {C : Closure slots} {E : Closure n}
    (captured : Instantiates context telescope env) (wellFormed : Context.WellFormed telescope lexical)
    (ambient : context.WellFormed) (expected : TrackedType lexical (.sigma D C))
    (first : TrackedCheck lexical expression D term)
    (oldArgument : Evaluates lexical.values term original) (opened : AppliesClosure C original originalFiber)
    (rawArgument : Evaluates env term a) (domainReplay : Value.Reevaluates env D A)
    (closureReplay : Closure.Reevaluates env C E) :
    ∃ fiber, AppliesClosure E a fiber ∧ Value.Reevaluates env originalFiber fiber := by
  have firstKnown := ((TypingDerivation.check first.1).verified ⟨wellFormed.tracked, first.2.1, first.2.2⟩).comparisons
  have saved := captured.trackedExact wellFormed ambient
  have assigned := saved.capture.atIdentity ambient.trackedExact.computed saved.replay
  obtain ⟨_, _, model⟩ := StableType.at_replay expected.stable assigned (.sigma domainReplay closureReplay)
  cases model with
  | sigma domainModel fiberModels =>
    rename_i family
    obtain ⟨_, _, left, right, member⟩ := first.1.relatedEvaluation firstKnown assigned (first.2.1.stable assigned)
    cases rawArgument.deterministic left
    cases rawArgument.deterministic right
    have argument := member.member domainReplay domainReplay domainModel
    have openedRaw := family.leftApplies argument
    rw [Closure.rename_id] at openedRaw
    have firstReplay := oldArgument.reevaluates rawArgument saved.capture.original
    exact ⟨_, openedRaw, opened.reevaluates openedRaw (.lam closureReplay) firstReplay⟩

theorem InstantiatedChecking.pairSources {context : SemanticContext n} {A a b : Value n}
    (typed : InstantiatedChecking context (.cons first last) (.pair a b) A)
    (ambient : context.WellFormed) :
    ∃ domain codomain fiber, A = .sigma domain codomain ∧
      InstantiatedChecking context first a domain ∧ AppliesClosure codomain a fiber ∧
      InstantiatedChecking context last b fiber := by
  obtain ⟨_, _, _, _, _, lexical, captured, ⟨checked, expected, support⟩, run, replay⟩ := typed
  cases checked with
  | conv impossible _ => cases impossible
  | cons first oldArgument opened last =>
    have tracked := lexical.tracked
    have input : (TypingDerivation.check (.cons first oldArgument opened last)).TrackedInput :=
      ⟨tracked, expected, support⟩
    have firstTracked := TrackedCheck.fromChild
      (TypingDerivation.Child.pairHead (first := first) (ev := oldArgument) (app := opened) (tail := last)) input
    have lastTracked := TrackedCheck.fromChild
      (TypingDerivation.Child.pairTail (first := first) (ev := oldArgument) (app := opened) (tail := last)) input
    cases run with
    | cons headRun tailRun =>
      cases replay with
      | sigma domainReplay closureReplay =>
        obtain ⟨_, openedRaw, resultReplay⟩ := captured.pairReplay lexical ambient expected firstTracked
          oldArgument opened headRun domainReplay closureReplay
        exact ⟨_, _, _, rfl, ⟨_, _, _, _, _, lexical, captured, firstTracked, headRun, domainReplay⟩,
          openedRaw, ⟨_, _, _, _, _, lexical, captured, lastTracked, tailRun, resultReplay⟩⟩

theorem InstantiatedChecking.projectFirstAtReplayedType {context : SemanticContext n} {A D a b : Value n}
    {C E : Closure n} (pair : InstantiatedChecking context (.cons first last) (.pair a b) (.sigma D E))
    (types : Conversion.TypesAgree (.sigma A C) (.sigma D E)) (ambient : context.WellFormed) :
    InstantiatedChecking context first a D ∧ Conversion.TypesAgree A D := by
  obtain ⟨_, _, _, same, head, _, _⟩ := pair.pairSources ambient
  cases same
  exact ⟨head, types.sigmaDomains⟩

theorem InstantiatedChecking.projectSecondAtReplayedType {context : SemanticContext n} {A D a b X : Value n}
    {C E : Closure n} (pair : InstantiatedChecking context (.cons first last) (.pair a b) (.sigma D E))
    (caller : ComparableType context (.sigma A C)) (types : Conversion.TypesAgree (.sigma A C) (.sigma D E))
    (fiber : AppliesClosure C a X) (ambient : context.WellFormed) :
    ∃ revised, InstantiatedChecking context last b revised ∧ Conversion.TypesAgree X revised := by
  obtain ⟨_, _, _, same, head, opened, tail⟩ := pair.pairSources ambient
  cases same
  obtain ⟨stable, replay⟩ := head.stableAtReplay ambient
  obtain ⟨_, atCaller, agrees⟩ := (pair.comparableType ambient).sigmaFibers caller types.symm
    ambient.trackedExact.computed stable replay opened
  cases fiber.deterministic atCaller
  exact ⟨_, tail, agrees.symm⟩

end Tartlet.Proofs
