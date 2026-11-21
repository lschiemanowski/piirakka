import Tartlet.Proofs.JudgmentOrigins

/-!
# Verifying conversion in typing derivations

The induction uses the earlier typing premises to find the origins
of the compared values. Read-back then supplies the local conversion
proof under substitution. The same induction tracks the exact types
that a judgment returns.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem TrackedType.compare {context : SemanticContext n} {A B : Value n}
    (computed : ContextComputation context)
    (left : TrackedType context A) (right : TrackedType context B)
    (agreement : Conversion.TypesAgree A B) :
    DiagonalTypeComparison context context A B := by
  obtain ⟨_, _, lhs, rhs, same⟩ := agreement
  exact lhs.compares rhs same left.stable right.stable BindingComparison.refl
    (QuotedComparisons.of_spineOrigins (QuotedSpineOrigins.ofEvidence ⟨computed, left⟩)
      (QuotedSpineOrigins.ofEvidence ⟨computed, right⟩))

private theorem TrackedOperand.compare {context : SemanticContext n} {A a b : Value n}
    (computed : ContextComputation context)
    (left : TrackedOperand context A a) (right : TrackedOperand context A b)
    (agreement : Conversion.ValuesAgree A a b) :
    DiagonalValueComparison context context A A a b := by
  obtain ⟨_, _, lhs, rhs, same⟩ := agreement
  exact lhs.compares rhs same left.stable right.stable
    (DiagonalTypeComparison.identical (StableOperand.type left.stable)) BindingComparison.refl
    (QuotedComparisons.of_spineOrigins (QuotedSpineOrigins.ofEvidence ⟨computed, left⟩)
      (QuotedSpineOrigins.ofEvidence ⟨computed, right⟩))

private theorem TypingDerivation.localComparisons {node : TypingDerivation}
    (input : node.TrackedInput) (earlier : node.EarlierVerification) : LocalComparisons node where
  check := by
    intro _ _ _ _ _ _ _ _ _ _ _ typed agrees path sub left right
    obtain ⟨⟨tracked, expected, _⟩, prior⟩ := path.trackedInput input earlier
    have actual := prior (.single (.convTerm (t := typed) (eqv := agrees))) tracked
    exact DiagonalTypeComparison.localComparison (TrackedType.compare tracked.computed actual.output expected agrees)
      sub left right
  motive := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed agrees opened evaluated path sub left right
    obtain ⟨⟨tracked, expected, _⟩, prior⟩ := path.trackedInput input earlier
    have actual := prior (.single (.synthMotiveTerm (t := typed) (eqv := agrees)
      (opened := opened) (ev := evaluated))) tracked
    obtain ⟨_, domain, _, _⟩ := actual.output.piParts
    exact DiagonalTypeComparison.localComparison (TrackedType.compare tracked.computed domain expected agrees)
      sub left right
  endpoints := by
    intro _ _ _ _ _ _ _ _ _ _ agrees path sub _ _ _ _ _ _ _ _ atType _ left right model _ _
    obtain ⟨⟨tracked, expected, _⟩, _⟩ := path.trackedInput input earlier
    obtain ⟨_, first, last⟩ := expected.equalityParts
    exact DiagonalValueComparison.localEndpoints (TrackedOperand.compare tracked.computed first last agrees)
      sub atType left right model

private theorem TypingDerivation.trackedOutput {node : TypingDerivation}
    (input : node.TrackedInput) (earlier : node.EarlierVerification)
    (comparisons : LocalComparisons node) : node.TrackedOutput := by
  cases node with
  | check => exact True.intro
  | formation formed =>
    cases formed with
    | type typing evaluated =>
      exact input.trackSynthesis typing (comparisons.forChild (.formedType (s := typing) (ev := evaluated))) evaluated
  | motive formed => exact input.1.trackFamily formed comparisons input.2.1
  | synth typed =>
    cases typed with
    | var slot => exact input.declaration slot
    | «universe» level => exact TrackedType.universe (level + 1)
    | nat | atom | trivial | absurd => exact TrackedType.universe 0
    | pi | sigma | eq => exact TrackedType.universe _
    | ann formed body =>
      exact (earlier (.single (.annType (A := formed) (t := body))) input).output.asType
    | app function argument evaluated applied =>
      let fnEdge := TypingDerivation.Child.appFunction (f := function) (a := argument) (ev := evaluated) (app := applied)
      let argEdge := TypingDerivation.Child.appArgument (f := function) (a := argument) (ev := evaluated) (app := applied)
      obtain ⟨_, domain, family, replay⟩ := (earlier (.single fnEdge) input).output.piParts
      have checked := earlier (.single argEdge) (argEdge.trackedInput input earlier)
      exact family.apply replay (input.trackCheck argument checked.comparisons domain evaluated) input.computed applied
    | car pair =>
      obtain ⟨_, domain, _, _⟩ := (earlier (.single (.carPair (p := pair))) input).output.sigmaParts
      exact domain
    | cdr pair evaluated first applied =>
      let edge := TypingDerivation.Child.cdrPair (p := pair) (ev := evaluated) (first := first) (app := applied)
      have verified := earlier (.single edge) input
      obtain ⟨_, _, family, replay⟩ := verified.output.sigmaParts
      exact family.apply replay ((input.trackSynthesis pair verified.comparisons evaluated).projectFirst first)
        input.computed applied
    | indNat target motive atZero base step evaluated atTarget =>
      let targetEdge := TypingDerivation.Child.indNatTarget
        (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget)
      let motiveEdge := TypingDerivation.Child.indNatMotive
        (t := target) (M := motive) (z := atZero) (b := base) (s := step) (ev := evaluated) (atTarget := atTarget)
      have checked := earlier (.single targetEdge) ⟨input, TrackedType.nat, True.intro⟩
      have formed := earlier (.single motiveEdge) ⟨input, TrackedType.nat, True.intro⟩
      exact (formed.output.applyAsMotive (input.trackCheck target checked.comparisons TrackedType.nat evaluated)
        input.computed atTarget).asType
    | replace proof motive atStart base atFinish =>
      let proofEdge := TypingDerivation.Child.replaceProof
        (p := proof) (M := motive) (start := atStart) (b := base) (finish := atFinish)
      let motiveEdge := TypingDerivation.Child.replaceMotive
        (p := proof) (M := motive) (start := atStart) (b := base) (finish := atFinish)
      obtain ⟨_, _, last⟩ := (earlier (.single proofEdge) input).output.equalityParts
      have formed := earlier (.single motiveEdge) (motiveEdge.trackedInput input earlier)
      exact (formed.output.applyAsMotive last input.computed atFinish).asType
    | indAbsurd proof formed =>
      exact (earlier (.single (.indAbsurdType (p := proof) (A := formed))) input).output.asType

/-- Every typing judgment with tracked inputs has stable comparisons
    and provides the origins of its output. -/
theorem TypingDerivation.verified (node : TypingDerivation) : node.TrackedInput → node.Verified := by
  induction node using TypingDerivation.earlier_wellFounded.induction with
  | h node previous =>
    intro input
    have earlier : node.EarlierVerification := fun {_} path => previous _ path
    have comparisons := node.localComparisons input earlier
    exact ⟨comparisons, node.trackedOutput input earlier comparisons⟩

end Tartlet.Proofs
