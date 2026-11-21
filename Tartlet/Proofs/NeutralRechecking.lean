import Tartlet.Proofs.AlignedContexts
import Tartlet.Proofs.SpineReplay

/-!
# Rechecking a blocked computation

Read-back reconstructs a synthesizing expression from the spine.
The checker computes the types of its operands and results again.
Comparing the rechecked operands under substitution accounts for
the dependent result type at an application or second projection.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

def RecheckedNeutral (source target : SemanticContext n) (normal : Term n)
    (stored : Value n) (head : Neutral n) : Prop :=
  ∃ term type revisedHead, Synthesizes target normal.eraseLevels term type ∧
    Evaluates target.values term (.neutral type revisedHead) ∧
    DiagonalValueComparison source target stored type (.neutral stored head) (.neutral type revisedHead)

theorem RecheckedNeutral.var {source target : SemanticContext n} {A : Value n}
    (contexts : AlignedContexts source target) (spine : SpineOrigin source A (.var slot)) :
    RecheckedNeutral source target (.var slot) A (.var slot) := by
  cases spine with
  | var found =>
    obtain ⟨stored, reflected⟩ := (contexts.reflected slot).mp ⟨_, found⟩
    have origin := (contexts.revised.stored slot).origin
    rw [reflected] at origin
    obtain ⟨known, _, _, _⟩ := origin.neutralView
    cases known.spine with
    | var exactType =>
      have run := Evaluates.var (env := target.values) slot
      have compared : DiagonalValueComparison source target (source.types.lookup slot)
          (target.types.lookup slot) (.neutral (source.types.lookup slot) (.var slot)) (target.values.lookup slot) :=
        contexts.compareReflected (.var found)
      rw [exactType] at run compared
      exact ⟨.var slot, _, _, .var slot, run, compared⟩

theorem TrackedContext.trackSynthesized {context : SemanticContext n} (tracked : TrackedContext context)
    (typing : Synthesizes context expression term type) (run : Evaluates context.values term value) :
    TrackedOperand context type value :=
  tracked.trackSynthesis typing ((TypingDerivation.synth typing).verified tracked).comparisons run

theorem RecheckedNeutral.agreements {source target : SemanticContext n} {A : Value n}
    (rechecked : RecheckedNeutral source target normal A head)
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source A (.neutral A head)) :
    ∃ term type value, Synthesizes target normal.eraseLevels term type ∧
      Evaluates target.values term value ∧ Conversion.TypesAgree A type ∧
      RelatedReadBack A type (.neutral A head) value := by
  obtain ⟨term, type, revisedHead, typed, evaluated, compared⟩ := rechecked
  have revised := contexts.revised.trackSynthesized typed evaluated
  have types : DiagonalTypeComparison source target A type :=
    DiagonalValueComparison.types original.stable revised.stable compared
  exact ⟨term, type, .neutral type revisedHead, typed, evaluated,
    contexts.typesAgreeAt (StableOperand.type original.stable) original.typeReplay revised.typeReplay types,
    contexts.valuesAgree original revised compared⟩

theorem RecheckedNeutral.reforms {source target : SemanticContext n}
    (rechecked : RecheckedNeutral source target normal (.universe level) head)
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source (.universe level) (.neutral (.universe level) head)) :
    ∃ revised, ReformedReadBackAt target normal level (.neutral (.universe level) head) revised := by
  obtain ⟨_, revisedType, revised, typed, evaluated, types, values⟩ := rechecked.agreements contexts original
  exact ⟨revised, ReformedReadBackAt.ofNeutralCode (inferred := revisedType) typed evaluated types values⟩

theorem RecheckedNeutral.checksAbsurd {source target : SemanticContext n}
    (rechecked : RecheckedNeutral source target normal .absurd head)
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source .absurd (.neutral .absurd head)) :
    RecheckedReadBack target (.the .absurd normal) .absurd .absurd (.neutral .absurd head) := by
  obtain ⟨_, _, _, typed, evaluated, types, values⟩ := rechecked.agreements contexts original
  exact RecheckedReadBack.ofAbsurdNeutral typed evaluated types values

/-- The stored type comes from the spine. To check the quoted expression
    at the revised expected type, compose agreement with the original
    stored type, the original conversion, and agreement of expected types. -/
theorem RecheckedNeutral.checks {source target : SemanticContext n} {stored A B : Value n}
    (rechecked : RecheckedNeutral source target normal stored head)
    (contexts : AlignedContexts source target)
    (original : TrackedOperand source stored (.neutral stored head))
    (atExpected : TrackedOperand source A (.neutral stored head))
    (expected : TrackedType target B) (support : B.Supported target.Reflected)
    (cast : DiagonalTypeComparison source source stored A)
    (comparison : DiagonalTypeComparison source target A B) :
    RecheckedReadBack target normal A B (.neutral stored head) := by
  obtain ⟨term, inferred, revisedHead, typed, evaluated, compared⟩ := rechecked
  have revised := contexts.revised.trackSynthesized typed evaluated
  have inferredComparison : DiagonalTypeComparison source target stored inferred :=
    DiagonalValueComparison.types original.stable revised.stable compared
  have inferredAgreement := contexts.typesAgreeAt (StableOperand.type original.stable)
    original.typeReplay revised.typeReplay inferredComparison
  have castAgreement := cast.typesAgreeAtIdentity original.typeReplay atExpected.typeReplay contexts.original.computed
  have expectedAgreement := contexts.typesAgreeAt (StableOperand.type atExpected.stable)
    atExpected.typeReplay expected.replay comparison
  have checked := Checks.conv typed (inferredAgreement.symm.trans (castAgreement.trans expectedAgreement))
  have verified := (TypingDerivation.check checked).verified ⟨contexts.revised, expected, support⟩
  have atRevised := contexts.revised.trackCheck checked verified.comparisons expected evaluated
  have values : DiagonalValueComparison source target A B (.neutral stored head) (.neutral inferred revisedHead) :=
    DiagonalValueComparison.atExpected (StableOperand.type original.stable)
      (StableOperand.type revised.stable) cast comparison compared
  exact ⟨term, _, checked, evaluated, contexts.valuesAgree atExpected atRevised values⟩

theorem Conversion.TypesAgree.piShape {A B : Value n}
    (agreement : Conversion.TypesAgree (.pi A C) B) :
    ∃ D E, B = .pi D E := by
  obtain ⟨_, _, left, right, same⟩ := agreement
  cases left with
  | pi _ _ _ =>
    cases right with
    | pi => exact ⟨_, _, rfl⟩
    | neutral read => cases read <;> exact False.elim same
    | _ => exact False.elim same

theorem Conversion.TypesAgree.sigmaShape {A B : Value n}
    (agreement : Conversion.TypesAgree (.sigma A C) B) :
    ∃ D E, B = .sigma D E := by
  obtain ⟨_, _, left, right, same⟩ := agreement
  cases left with
  | sigma _ _ _ =>
    cases right with
    | sigma => exact ⟨_, _, rfl⟩
    | neutral read => cases read <;> exact False.elim same
    | _ => exact False.elim same

theorem RecheckedNeutral.car {source target : SemanticContext n} {A : Value n}
    (contexts : AlignedContexts source target)
    (pair : TrackedOperand source (.sigma A C) (.neutral (.sigma A C) head))
    (rechecked : RecheckedNeutral source target normal (.sigma A C) head) :
    RecheckedNeutral source target (.car normal) A (.car head) := by
  obtain ⟨term, _, _, typed, evaluated, compatible⟩ := rechecked
  have targetPair := contexts.revised.trackSynthesized typed evaluated
  have comparison : DiagonalTypeComparison source target (.sigma A C) _ :=
    DiagonalValueComparison.types pair.stable targetPair.stable compatible
  obtain ⟨_, _, rfl⟩ := Conversion.TypesAgree.sigmaShape
    (contexts.typesAgreeAt (StableOperand.type pair.stable) pair.typeReplay targetPair.typeReplay comparison)
  exact ⟨.car term, _, _, .car typed, .car evaluated .neutral,
    DiagonalValueComparison.car pair.stable targetPair.stable compatible .neutral .neutral⟩

theorem RecheckedNeutral.cdr {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (pair : TrackedOperand source (.sigma A C) (.neutral (.sigma A C) head))
    (rechecked : RecheckedNeutral source target normal (.sigma A C) head)
    (fiber : AppliesClosure C (.neutral A (.car head)) B) :
    RecheckedNeutral source target (.cdr normal) B (.cdr head) := by
  obtain ⟨term, _, _, typed, evaluated, compatible⟩ := rechecked
  let targetPair := contexts.revised.trackSynthesized typed evaluated
  have comparison : DiagonalTypeComparison source target (.sigma A C) _ :=
    DiagonalValueComparison.types pair.stable targetPair.stable compatible
  obtain ⟨_, _, rfl⟩ := Conversion.TypesAgree.sigmaShape
    (contexts.typesAgreeAt (StableOperand.type pair.stable) pair.typeReplay targetPair.typeReplay comparison)
  let targetType := ((TypingDerivation.synth typed).verified contexts.revised).output
  obtain ⟨_, revisedFiber⟩ := targetType.applySigma (targetPair.projectFirst .neutral) contexts.revised.computed
  exact ⟨.cdr term, _, _, .cdr typed evaluated .neutral revisedFiber, .cdr evaluated (.neutral revisedFiber),
    DiagonalValueComparison.cdr pair.stable targetPair.stable compatible .neutral .neutral
      fiber revisedFiber (.neutral fiber) (.neutral revisedFiber)⟩

theorem RecheckedNeutral.app {source target : SemanticContext n} {A a B : Value n}
    (contexts : AlignedContexts source target)
    (function : TrackedOperand source (.pi A C) (.neutral (.pi A C) head))
    (argument : TrackedOperand source A a)
    (rechecked : RecheckedNeutral source target functionNormal (.pi A C) head)
    (fiber : AppliesClosure C a B)
    (recheckArgument : ∀ {type}, TrackedType target type → type.Supported target.Reflected →
      DiagonalTypeComparison source target A type → RecheckedReadBack target argumentNormal A type a) :
    RecheckedNeutral source target (.app functionNormal argumentNormal) B (.app head ⟨A, a⟩) := by
  obtain ⟨fnTerm, _, _, fnTyped, fnEvaluated, compatible⟩ := rechecked
  have targetFunction := contexts.revised.trackSynthesized fnTyped fnEvaluated
  have originalType : StableType source (.pi A C) := StableOperand.type function.stable
  have comparison : DiagonalTypeComparison source target (.pi A C) _ :=
    DiagonalValueComparison.types function.stable targetFunction.stable compatible
  obtain ⟨D, E, rfl⟩ := Conversion.TypesAgree.piShape
    (contexts.typesAgreeAt originalType function.typeReplay targetFunction.typeReplay comparison)
  have targetType := ((TypingDerivation.synth fnTyped).verified contexts.revised).output
  obtain ⟨_, domain, _, _⟩ := targetType.piParts
  have support := (fnTyped.supportedType contexts.revised.typeSupport contexts.revised.valueSupport).1
  have domainComparison : DiagonalTypeComparison source target A D :=
    DiagonalTypeComparison.piDomain originalType targetType.stable comparison
  obtain ⟨argTerm, _, argTyped, argEvaluated, agree⟩ := recheckArgument domain support domainComparison
  have known := ((TypingDerivation.check argTyped).verified ⟨contexts.revised, domain, support⟩).comparisons
  have targetArgument := contexts.revised.trackCheck argTyped known domain argEvaluated
  have arguments : DiagonalValueComparison source target A D a _ :=
    TrackedOperand.compareReadBack argument targetArgument contexts.original.computed contexts.revised.computed
      contexts.bindings domainComparison agree
  obtain ⟨_, newFiber⟩ := targetType.applyPi targetArgument contexts.revised.computed
  exact ⟨.app fnTerm argTerm, _, _, .app fnTyped argTyped argEvaluated newFiber,
    .app fnEvaluated argEvaluated (.neutral newFiber), DiagonalValueComparison.app function.stable targetFunction.stable
      argument.stable targetArgument.stable compatible arguments fiber newFiber (.neutral fiber) (.neutral newFiber)⟩

theorem RecheckedNeutral.indAbsurd {source target : SemanticContext n} {A B : Value n}
    (contexts : AlignedContexts source target)
    (proof : TrackedOperand source .absurd (.neutral .absurd head))
    (code : TrackedType source A)
    (rechecked : RecheckedNeutral source target proofNormal .absurd head)
    (reformed : ReformedReadBackAt target codeNormal level A B) :
    RecheckedNeutral source target (.indAbsurd (.the .absurd proofNormal) codeNormal level)
      A (.indAbsurd head ⟨.universe level, A⟩ level) := by
  obtain ⟨proofTerm, value, checked, evaluated, _, _, _, read, _⟩ := rechecked.checksAbsurd contexts proof
  have neutral : ∃ head, value = .neutral .absurd head := by
    cases read with
    | absurd _ => exact ⟨_, rfl⟩
    | neutral impossible _ => exact impossible.elim
  obtain ⟨revisedHead, rfl⟩ := neutral
  have checkedProof := (TypingDerivation.check checked).verified ⟨contexts.revised, TrackedType.absurd, trivial⟩
  have targetProof := contexts.revised.trackCheck checked checkedProof.comparisons TrackedType.absurd evaluated
  obtain ⟨codeTerm, formed, agrees⟩ := reformed
  have targetCode := ((TypingDerivation.formation formed).verified contexts.revised).output.asType
  have types : DiagonalTypeComparison source target A B := contexts.compareTypes code targetCode agrees
  exact ⟨.indAbsurd proofTerm codeTerm level, _, _, .indAbsurd checked formed,
    .indAbsurd _ evaluated formed.evaluates, DiagonalValueComparison.indAbsurd proof.stable targetProof.stable types⟩

end Tartlet.Proofs
