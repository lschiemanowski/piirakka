import Tartlet.Proofs.InductionDenotation
import Tartlet.Proofs.IntroductionEvaluation

/-!
# Introductions returned by natural induction

A successor case uses the denotation of the predecessor and the
recursive result. Each application of the step function receives the
origins of its actual arguments and may follow its own saved body.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

private theorem naturalStepFormation {context : SemanticContext n} {M : Value n}
    (motive : Denotes context (.pi .nat (.syntax .empty (.universe level))) M) :
    ∃ i, InstantiatedFormation context indNatStepTerm (indNatStepType M) i := by
  obtain ⟨_, formed⟩ := indNatStepFormation level
  have lexical := Context.WellFormed.bind (type := .pi .nat (.universe level)) .empty (naturalMotiveFormation level)
  exact ⟨_, _, _, _, _, _, lexical, .bind .empty (.pi _ .nat) motive, formed, .pi _ .nat⟩

private theorem naturalTypeValid {context : SemanticContext n} : ValidType context .nat :=
  .formed (.type .nat .nat)

private theorem _root_.Tartlet.Semantics.Inducts.targetOrdinary {number : Value n}
    (run : Inducts number motive base step level value) : OrdinaryValue number := by
  cases run <;> trivial

theorem _root_.Tartlet.Semantics.Inducts.introductions {context : SemanticContext n}
    {number M b s Z A value : Value n} (run : Inducts number M b s level value)
    (ambient : context.WellFormed) (numberTyped : Denotes context .nat number)
    (motiveTyped : Denotes context (.pi .nat (.syntax .empty (.universe level))) M)
    (baseTyped : Denotes context Z b) (stepTyped : Denotes context (indNatStepType M) s)
    (base : IntroductionOrigin context Z b) (step : IntroductionOrigin context (indNatStepType M) s)
    (atZero : Applies M .zero Z) (atTarget : Applies M number A)
    (earlier : EvaluationTrace.EarlierIntroductions (context := context) (.induction run)) :
    IntroductionOrigin context A value :=
  match run with
  | .zero => by
    cases atTarget.deterministic atZero
    exact base
  | .neutral .. => .ordinary trivial
  | .add1 initial hypothesis last => by
    have predecessor := hypothesis.denotesPredecessor numberTyped
    obtain ⟨_, atPredecessor, validHypothesis⟩ := naturalMotiveApplies motiveTyped predecessor ambient
    have hypothesisIntro := hypothesis.introductions ambient predecessor motiveTyped baseTyped stepTyped
      base step atZero atPredecessor
      (fun path => earlier (.tail path (.inductionHypothesis (step := initial) (hypothesis := hypothesis) (apply := last))))
    have hypothesisTyped := hypothesis.denotesResult predecessor motiveTyped baseTyped stepTyped atZero atPredecessor
    obtain ⟨_, formedStep⟩ := naturalStepFormation motiveTyped
    have firstFiber := stepAtPredecessor atPredecessor
    have firstType := formedStep.pi.2 predecessor firstFiber
    have first := step.apply (formedStep.valid.trackedExact ambient).comparable ambient
      (.ofDenotation (.ordinary hypothesis.targetOrdinary) naturalTypeValid predecessor ambient)
      firstFiber initial (fun edge =>
        (earlier (.tail (.single edge) (.initialStep (step := initial) (hypothesis := hypothesis) (apply := last)))).check)
    exact first.apply (firstType.trackedExact ambient).comparable ambient
      (.ofDenotation hypothesisIntro validHypothesis hypothesisTyped ambient)
      (stepAtHypothesis atTarget) last (fun edge =>
        (earlier (.tail (.single edge) (.stepApplied (step := initial) (hypothesis := hypothesis) (apply := last)))).check)
termination_by structural run

theorem naturalInductionIntroductions {context : SemanticContext n} (ambient : context.WellFormed) :
    NaturalInductionIntroductions context := by
  intro slots env target motive base step number M b s value level targetRun motiveRun baseRun stepRun run below
  intro _ lexicalContext _ _ _ capture typed replay
  cases typed with
  | indNat subject family zero baseTyping next original applied =>
    have domain : FormsType lexicalContext .nat .nat .nat 0 := .type .nat .nat
    obtain ⟨_, atZero, zeroReplay⟩ := applyCapturedMotive family domain Checks.zero Evaluates.zero zero
      capture.lexical capture.instantiates ambient motiveRun Evaluates.zero
    obtain ⟨_, atTarget, targetReplay⟩ := applyCapturedMotive family domain subject original applied
      capture.lexical capture.instantiates ambient motiveRun targetRun
    cases replay.deterministic targetReplay
    have tracked := capture.lexical.tracked
    have checkedBase := TrackedCheck.fromChild (TypingDerivation.Child.indNatBase
      (t := subject) (M := family) (z := zero) (b := baseTyping) (s := next) (ev := original) (atTarget := applied)) tracked
    have checkedStep := TrackedCheck.fromChild (TypingDerivation.Child.indNatStep
      (t := subject) (M := family) (z := zero) (b := baseTyping) (s := next) (ev := original) (atTarget := applied)) tracked
    have motiveReplay := family.evaluates.reevaluates motiveRun (capture.instantiates.realizesValues capture.lexical)
    have stepReplay := RelatedMotive.stepTypeReplay motiveReplay
    have motiveTyped := family.denotesNaturalMotiveInInstantiation capture.lexical capture.instantiates ambient motiveRun
    have naturalZero : Denotes context .nat .zero := .checked .zero .zero
    obtain ⟨_, comparedZero, validBase⟩ := naturalMotiveApplies motiveTyped naturalZero ambient
    cases atZero.deterministic comparedZero
    have numberCheck : InstantiatedChecking context target number .nat := ⟨_, _, _, _, _, capture.lexical,
      capture.instantiates, TrackedCheck.atFormation subject domain tracked, targetRun, .nat⟩
    have baseCheck : InstantiatedChecking context base b _ :=
      ⟨_, _, _, _, _, capture.lexical, capture.instantiates, checkedBase, baseRun, zeroReplay⟩
    have stepCheck : InstantiatedChecking context step s (indNatStepType M) :=
      ⟨_, _, _, _, _, capture.lexical, capture.instantiates, checkedStep, stepRun, stepReplay⟩
    have baseIntro := (below (.single (.inductionBase (target := targetRun) (motive := motiveRun)
      (base := baseRun) (step := stepRun) (run := run)))).check capture checkedBase zeroReplay
    have stepIntro := (below (.single (.inductionStep (target := targetRun) (motive := motiveRun)
      (base := baseRun) (step := stepRun) (run := run)))).check capture checkedStep stepReplay
    exact run.introductions ambient (numberCheck.denotes ambient naturalTypeValid) motiveTyped
      (baseCheck.denotes ambient validBase) (stepCheck.denotes ambient (validIndNatStep_of_denotes motiveTyped))
      baseIntro stepIntro atZero atTarget
      (fun path => below (.tail path (.inductionRun (target := targetRun) (motive := motiveRun)
        (base := baseRun) (step := stepRun) (run := run))))

theorem Evaluates.introductions {context : SemanticContext n} {env : Environment n slots}
    (run : Evaluates env term value) (ambient : context.WellFormed) :
    TermIntroductions context env term value := by
  refine Evaluates.introductions_of_naturalInduction ambient ?_ run
  exact @naturalInductionIntroductions n context ambient

end Tartlet.Proofs
