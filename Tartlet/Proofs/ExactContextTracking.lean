import Tartlet.Proofs.DenotationOrigins

/-!
# Tracking the exact semantic context

For a weakened lambda, reform the expected Π type in the earlier
context and recheck the original body there. Track that evaluation
before weakening. Its closure keeps the original lexical slots,
and conversion recovers the supplied type in the extended context.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem tracksWeakenedLambdasThrough (limit : Nat) : TracksWeakenedLambdasThrough limit := by
  intro _ _ source target rename domain codomain expression body bodyType _ extension _ opened checked expected support
  have typed := Checks.lam opened checked
  obtain ⟨_, _, _, _, formed, revised, agrees⟩ := typed.reformInEarlierContext
    extension.reindexedContexts extension.injective extension.targetTracked (ReindexedValue.refl _) expected support
  have lexical := extension.sourceTracked
  have verified := (TypingDerivation.formation formed).verified lexical
  have reformed := verified.output.asType
  have known := (TypingDerivation.check revised).verified
    ⟨lexical, reformed, formed.evaluates.supported lexical.valueSupport⟩
  have value := lexical.trackCheck revised known.comparisons reformed (.lam body)
  have moved := extension.tracksOperand value
  have comparison : DiagonalTypeComparison target target _ _ :=
    TrackedType.compare extension.targetTracked.computed (extension.tracksType reformed) expected
      (agrees.rename rename).symm
  exact moved.convert expected.stable expected.replay comparison

theorem _root_.Tartlet.Semantics.SemanticContext.WellFormed.trackedExact {context : SemanticContext n}
    (wellFormed : context.WellFormed) : TrackedContext context :=
  wellFormed.trackWithWeakenedLambdas (tracksWeakenedLambdasThrough n)

theorem _root_.Tartlet.Semantics.ValidType.trackedExact {context : SemanticContext n} {A : Value n}
    (valid : ValidType context A) (wellFormed : context.WellFormed) : TrackedType context A :=
  valid.trackWithWeakenedLambdas wellFormed (tracksWeakenedLambdasThrough n)

theorem _root_.Tartlet.Semantics.Denotes.trackedExact {context : SemanticContext n} {A a : Value n}
    (denotes : Denotes context A a) (wellFormed : context.WellFormed) (expected : TrackedType context A)
    (support : A.Supported context.Reflected) : TrackedOperand context A a :=
  denotes.trackWithWeakenedLambdas wellFormed expected support (tracksWeakenedLambdasThrough n)

theorem _root_.Tartlet.Semantics.Instantiates.trackedExact {context : SemanticContext n}
    {source : SemanticContext slots} {env : Environment n slots}
    (captured : Instantiates context telescope env) (lexical : Context.WellFormed telescope source)
    (wellFormed : context.WellFormed) : TrackedInstantiation source context env :=
  captured.trackWithWeakenedLambdas lexical wellFormed (tracksWeakenedLambdasThrough n)

end Tartlet.Proofs
