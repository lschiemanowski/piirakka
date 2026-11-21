import Tartlet.Proofs.ExactIntroductions

/-!
# Following exact introductions through evaluation

The induction follows the evaluator's calls. Every lexical slot brings
its introduction evidence, and beta adds the actual argument to the
lambda's original slots. The induction case receives the same access
to earlier calls for its recursive step applications.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem TermIntroductions.ofSynthesis {context : SemanticContext n} {env : Environment n slots}
    (ambient : context.WellFormed) (shape : SynthesizingShape term)
    (synthesis : SynthesisIntroductions context env term value) : TermIntroductions context env term value where
  synthesize := synthesis
  check := by
    intro _ _ _ _ _ capture original replay
    cases original.1 with
    | conv typed agrees =>
      have expected := original.2.1
      have inferred := ((TypingDerivation.synth typed).verified capture.lexical.tracked).output
      have comparison : DiagonalTypeComparison _ _ _ _ :=
        TrackedType.compare capture.lexical.tracked.computed inferred expected agrees
      obtain ⟨_, _, earlier, later, agreement⟩ :=
        capture.instantiates.replayAgreement capture.lexical ambient inferred.stable expected.stable comparison
      cases replay.deterministic later
      exact .converted (synthesis capture typed earlier) agreement
    | lam | cons | zero | add1 | sole | quote | same => exact shape.elim

private theorem TermIntroductions.ofChecking {context : SemanticContext n} {env : Environment n slots}
    (shape : ∀ {source : SemanticContext slots} {expression type}, Synthesizes source expression term type → False)
    (checking : CheckingIntroductions context env term value) : TermIntroductions context env term value where
  check := checking
  synthesize := by
    intro _ _ _ _ _ _ typed _
    exact (shape typed).elim

private theorem TermIntroductions.ordinary {context : SemanticContext n} {env : Environment n slots}
    (ordinary : OrdinaryValue value) : TermIntroductions context env term value :=
  ⟨fun _ _ _ => .ordinary ordinary, fun _ _ _ => .ordinary ordinary⟩

private def EvaluationTrace.introductions (context : SemanticContext n) : EvaluationTrace → Prop
  | @EvaluationTrace.term k _ env expression value _ =>
    ∀ same : k = n, TermIntroductions context (same ▸ env) expression (same ▸ value)
  | _ => True

def EvaluationTrace.EarlierIntroductions {context : SemanticContext n} (trace : EvaluationTrace) : Prop :=
  ∀ {slots} {env : Environment n slots} {term value} {run : Evaluates env term value},
    EvaluationTrace.Earlier (.term run) trace → TermIntroductions context env term value

def NaturalInductionIntroductions (context : SemanticContext n) : Prop :=
  ∀ {slots} {env : Environment n slots} {target motive base step : Term slots}
    {number M b s value : Value n} {level : Nat}
    {targetRun : Evaluates env target number} {motiveRun : Evaluates env motive M}
    {baseRun : Evaluates env base b} {stepRun : Evaluates env step s}
    {run : Inducts number M b s level value},
    EvaluationTrace.EarlierIntroductions (context := context)
      (.term (.indNat level targetRun motiveRun baseRun stepRun run)) →
    SynthesisIntroductions context env (.indNat target motive base step level) value

set_option maxHeartbeats 850000 in
theorem Evaluates.introductions_of_naturalInduction {context : SemanticContext n} {env : Environment n slots}
    (ambient : context.WellFormed) (inductionCase : NaturalInductionIntroductions context)
    (run : Evaluates env term value) : TermIntroductions context env term value := by
  have all (trace : EvaluationTrace) : trace.introductions context := by
    induction trace using EvaluationTrace.earlier_wellFounded.induction with
    | h trace earlier =>
      cases trace with
      | term run =>
        intro same
        cases same
        have below : EvaluationTrace.EarlierIntroductions (context := context) (.term run) :=
          fun {slots env term value run} path => earlier (.term run) path rfl
        cases run with
        | var slot =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed replay
          cases typed
          exact capture.origins (slot := slot) replay
        | the annotation body =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed replay
          cases typed with
          | ann formed checked =>
            exact (below (.single (.annotation (A := annotation) (run := body)))).check capture
              (TrackedCheck.atFormation checked formed capture.lexical.tracked) replay
        | pi codomain domain =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed _
          have typing : InstantiatedTyping context _ _ :=
            ⟨_, _, _, _, _, capture.lexical, capture.instantiates, .inl typed, .pi codomain domain⟩
          obtain ⟨_, formed⟩ := typing.piFormation
          exact .pi formed
        | sigma codomain domain =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed _
          have typing : InstantiatedTyping context _ _ :=
            ⟨_, _, _, _, _, capture.lexical, capture.instantiates, .inl typed, .sigma codomain domain⟩
          obtain ⟨_, formed⟩ := typing.sigmaFormation
          exact .sigma formed
        | eq carrier left right =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed _
          have typing : InstantiatedTyping context _ _ :=
            ⟨_, _, _, _, _, capture.lexical, capture.instantiates, .inl typed, .eq carrier left right⟩
          obtain ⟨_, formed⟩ := typing.equalityFormation
          exact .equality formed
        | lam body =>
          refine TermIntroductions.ofChecking (fun typed => by cases typed) ?_
          intro _ _ _ _ _ capture typed replay
          have type := capture.instantiates.comparableType capture.lexical ambient typed.2.1 replay
          cases typed.1 with
          | conv impossible _ => cases impossible
          | lam opened checked =>
            cases replay with
            | pi domain codomain =>
              exact .lambda capture.lexical capture.instantiates capture.origins typed domain codomain type
        | app function argument applied =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed resultReplay
          cases typed with
          | app fn checked oldArg oldFiber =>
            have arg := TrackedCheck.fromChild (TypingDerivation.Child.appArgument
              (f := fn) (a := checked) (ev := oldArg) (app := oldFiber)) capture.lexical.tracked
            obtain ⟨_, _, _, domain, closure, fiber, result⟩ :=
              capture.instantiates.applicationTypes capture.lexical ambient fn checked oldArg oldFiber argument
            cases resultReplay.deterministic result
            have atFunction := (below (.single (.appFunction
              (f := function) (a := argument) (applied := applied)))).synthesize capture fn (.pi domain closure)
            have atArgument := (below (.single (.appArgument
              (f := function) (a := argument) (applied := applied)))).check capture arg domain
            have argumentTyping : InstantiatedChecking context _ _ _ :=
              ⟨_, _, _, _, _, capture.lexical, capture.instantiates, arg, argument, domain⟩
            have fnType := ((TypingDerivation.synth fn).verified capture.lexical.tracked).output
            have caller := capture.instantiates.comparableType capture.lexical ambient fnType (.pi domain closure)
            exact atFunction.apply caller ambient (.ofChecking atArgument argumentTyping ambient) fiber applied
              (fun edge => (below (.tail (.single edge) (.appRun
                (f := function) (a := argument) (applied := applied)))).check)
        | cons head tail =>
          refine TermIntroductions.ofChecking (fun typed => by cases typed) ?_
          intro _ _ _ _ _ capture typed replay
          have type := capture.instantiates.comparableType capture.lexical ambient typed.2.1 replay
          cases typed.1 with
          | conv impossible _ => cases impossible
          | cons first oldArg opened last =>
            have tracked := capture.lexical.tracked
            have input : (TypingDerivation.check (.cons first oldArg opened last)).TrackedInput :=
              ⟨tracked, typed.2.1, typed.2.2⟩
            have firstTyping := TrackedCheck.fromChild (TypingDerivation.Child.pairHead
              (first := first) (ev := oldArg) (app := opened) (tail := last)) input
            have lastTyping := TrackedCheck.fromChild (TypingDerivation.Child.pairTail
              (first := first) (ev := oldArg) (app := opened) (tail := last)) input
            cases replay with
            | sigma domain closure =>
              obtain ⟨_, fiber, result⟩ := capture.instantiates.pairReplay capture.lexical ambient typed.2.1
                firstTyping oldArg opened head domain closure
              have atHead := (below (.single (.pairHead (head := head) (tail := tail)))).check capture firstTyping domain
              have atTail := (below (.single (.pairTail (head := head) (tail := tail)))).check capture lastTyping result
              have firstCheck : InstantiatedChecking context _ _ _ :=
                ⟨_, _, _, _, _, capture.lexical, capture.instantiates, firstTyping, head, domain⟩
              obtain ⟨stable, replay⟩ := firstCheck.stableAtReplay ambient
              exact .pair type stable replay fiber atHead atTail
        | car pair projected =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed replay
          cases typed with
          | car subject =>
            have expected := ((TypingDerivation.synth subject).verified capture.lexical.tracked).output
            obtain ⟨_, _, revised, _, _⟩ := capture.instantiates.replayAgreement capture.lexical ambient
              expected.stable expected.stable (DiagonalTypeComparison.identical expected.stable)
            cases revised with
            | sigma domain closure =>
              cases replay.deterministic domain
              have origin := (below (.single (.carPair (pair := pair) (projected := projected)))).synthesize
                capture subject (.sigma domain closure)
              exact origin.projectFirst ambient.trackedExact.computed projected
        | cdr pair projected =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed replay
          cases typed with
          | cdr subject oldPair oldFirst oldFiber =>
            obtain ⟨_, first⟩ := projected.firstExists
            obtain ⟨_, _, _, domain, closure, fiber, result⟩ := capture.instantiates.secondProjectionTypes
              capture.lexical ambient subject oldPair oldFirst oldFiber pair first
            cases replay.deterministic result
            have origin := (below (.single (.cdrPair (pair := pair) (projected := projected)))).synthesize
              capture subject (.sigma domain closure)
            have expected := ((TypingDerivation.synth subject).verified capture.lexical.tracked).output
            have caller := capture.instantiates.comparableType capture.lexical ambient expected (.sigma domain closure)
            exact origin.projectSecond caller ambient.trackedExact.computed first fiber projected
        | replace level proof motive base transported =>
          refine TermIntroductions.ofSynthesis ambient trivial ?_
          intro _ _ _ _ _ capture typed replay
          cases typed with
          | replace proofTyping family start checked finish =>
            have baseTyping := TrackedCheck.fromChild (TypingDerivation.Child.replaceBase
              (p := proofTyping) (M := family) (start := start) (b := checked) (finish := finish)) capture.lexical.tracked
            obtain ⟨_, _, _, _, _, _, _, _, atBase, atResult, agrees⟩ :=
              capture.instantiates.transportTypes capture.lexical ambient proofTyping family start finish proof motive
            cases replay.deterministic atResult
            cases transported with
            | neutral => exact .ordinary trivial
            | same =>
              have origin := (below (.single (.transportBase
                (level := level) (proof := proof) (motive := motive) (base := base) (run := .same)))).check
                capture baseTyping atBase
              exact .converted origin (agrees rfl)
        | indNat level target motive base step induction =>
          exact TermIntroductions.ofSynthesis ambient trivial
            (inductionCase (targetRun := target) (motiveRun := motive) (baseRun := base)
              (stepRun := step) (run := induction) below)
        | «universe» | nat | atom | trivial | absurd | zero | add1 | sole | quote | same | indAbsurd =>
          exact TermIntroductions.ordinary (by trivial)
      | _ => exact True.intro
  exact all (.term run) rfl

end Tartlet.Proofs
