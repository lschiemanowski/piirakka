import Tartlet.Proofs.EvaluationOrigins
import Tartlet.Proofs.TrackedOperands

/-!
# Origins of natural induction

At a successor, the evaluator applies the step function twice. The
origin proof follows both calls and the recursive induction. At a
neutral, it records the motive, base and step at their stored types.
-/

namespace Tartlet.Proofs

open Tartlet.Semantics

theorem TrackedOperand.predecessor {context : SemanticContext n} {k : Value n}
    (successor : TrackedOperand context .nat (.add1 k)) : TrackedOperand context .nat k := by
  have replay := successor.valueReplay
  cases replay with
  | add1 prior => exact ⟨StableOperand.natPred successor.stable, successor.origin.predecessor, .nat, prior⟩

private theorem StableOperand.induction {context : SemanticContext n} {k M b s : Value n}
    (target : StableOperand context .nat k)
    (motive : StableOperand context (.pi .nat (.constant (.universe level))) M)
    (base : StableOperand context Z b) (step : StableOperand context (indNatStepType M) s)
    (atZero : Applies M .zero Z) (atTarget : Applies M k A) (run : Inducts k M b s level v) :
    StableOperand context A v := by
  intro m _ _ _ _ sub
  obtain ⟨_, _, leftNumber, rightNumber, numbers⟩ := target sub
  obtain ⟨F, G, leftMotive, rightMotive, motives⟩ := motive sub
  obtain ⟨_, _, leftBase, rightBase, bases⟩ := base sub
  obtain ⟨leftFunction, rightFunction, leftStep, rightStep, steps⟩ := step sub
  have relatedNumbers : RelatedNaturals _ _ := numbers.member .nat .nat (.nat (level := 0))
  have model : InterpretedAt .standard (level + 1)
      ((RelatedCandidate.nat (n := m)).pi (motiveCodomains .standard level RelatedCandidate.nat)) :=
    .pi .nat (fun _ => .sort (Nat.lt_succ_self level))
  have related : RelatedMotive .standard RelatedCandidate.nat level F G :=
    motives.member (.pi .nat (.syntax (.extend .empty .universe))) (.pi .nat (.syntax (.extend .empty .universe))) model
  have zeroL := related.leftApplies id (RelatedNaturals.zero (n := m))
  have zeroR := related.rightApplies id (RelatedNaturals.zero (n := m))
  have targetL := related.leftApplies id relatedNumbers
  have targetR := related.rightApplies id relatedNumbers
  rw [Value.rename_id] at zeroL zeroR targetL targetR
  have atBase := bases.member (atZero.reevaluates zeroL leftMotive .zero)
    (atZero.reevaluates zeroR rightMotive .zero) (related.fiberInterpreted id .zero)
  have atStep : (RelatedCandidate.nat.pi related.stepCodomains).holds id leftFunction rightFunction :=
    steps.member (RelatedMotive.stepTypeReplay leftMotive)
    (RelatedMotive.stepTypeReplay rightMotive) related.inductionStep
  obtain ⟨_, _, left, right, member⟩ := related.inducts atBase atStep relatedNumbers
  exact ⟨_, _, run.reevaluates left leftNumber leftMotive leftBase leftStep,
    run.reevaluates right rightNumber rightMotive rightBase rightStep, _, _, _, level,
    atTarget.reevaluates targetL leftMotive leftNumber, atTarget.reevaluates targetR rightMotive rightNumber,
    related.fiberInterpreted id relatedNumbers, member⟩

theorem stepAtPredecessor {M k Z : Value n} (applied : Applies M k Z) :
    AppliesClosure (.syntax (.extend .empty M)
      (.pi (.app (.var 1) (.var 0)) (.app (.var 2) (.add1 (.var 1))))) k
      (.pi Z (.syntax (.extend (.extend .empty M) k) (.app (.var 2) (.add1 (.var 1))))) :=
  .beta (.pi _ (.app (.var 1) (.var 0) applied))

theorem stepAtHypothesis {M k h A : Value n} (applied : Applies M (.add1 k) A) :
    AppliesClosure (.syntax (.extend (.extend .empty M) k) (.app (.var 2) (.add1 (.var 1)))) h A :=
  .beta (.app (.var 2) (.add1 (.var 1)) applied)

/-- Induction extends the origin proof with the arguments used by its
    two actual step calls. Recursive induction follows the smaller run. -/
theorem _root_.Tartlet.Semantics.Inducts.track {context : SemanticContext n} {k M b s v : Value n}
    (run : Inducts k M b s level v)
    (computed : ContextComputation context)
    (target : TrackedOperand context .nat k)
    (motive : TrackedOperand context (.pi .nat (.constant (.universe level))) M)
    (base : TrackedOperand context Z b) (step : TrackedOperand context (indNatStepType M) s)
    (atZero : Applies M .zero Z) (atTarget : Applies M k A)
    (earlier : EvaluationTrace.EarlierTermOrigins (context := context) (.induction run)) :
    TrackedOperand context A v :=
  match run with
  | .zero => by
    cases atTarget.deterministic atZero
    exact base
  | .add1 first hypothesis last => by
    have predecessor := target.predecessor
    obtain ⟨_, atPredecessor⟩ := motive.motiveApplies predecessor computed
    have applied := step.application predecessor computed (stepAtPredecessor atPredecessor) first (fun edge =>
      (earlier (.tail (.single edge) (.initialStep (step := first) (hypothesis := hypothesis) (apply := last)))).check)
    have recursive := hypothesis.track computed predecessor motive base step atZero atPredecessor
      (fun path => earlier (.tail path (.inductionHypothesis (step := first) (hypothesis := hypothesis) (apply := last))))
    exact applied.application recursive computed (stepAtHypothesis atTarget) last (fun edge =>
      (earlier (.tail (.single edge) (.stepApplied (step := first) (hypothesis := hypothesis) (apply := last)))).check)
  | .neutral storedZero storedTarget => by
    cases atZero.deterministic storedZero
    cases atTarget.deterministic storedTarget
    obtain ⟨⟨spine, _, _⟩, _, _, saved⟩ := target.origin.neutralView
    have type := atTarget.reevaluates atTarget motive.valueReplay target.valueReplay
    have value := (Inducts.neutral (level := level) atZero atTarget).reevaluates (.neutral (level := level) atZero atTarget)
      target.valueReplay motive.valueReplay base.valueReplay step.valueReplay
    have stable : StableOperand context _ _ :=
      StableOperand.induction target.stable motive.stable base.stable step.stable atZero atTarget
        (.neutral atZero atTarget)
    exact ⟨stable, .neutral (.indNat spine target.stable motive.stable base.stable step.stable atZero atTarget)
      stable ⟨type, value⟩
      (.indNat saved motive.origin motive.replay base.origin base.replay step.origin step.replay), type, value⟩
termination_by structural run

theorem SynthesizedInCapture.induction {context : SemanticContext n} {env : Environment n slots}
    {targetRun : Evaluates env target k} {motiveRun : Evaluates env motive M}
    {baseRun : Evaluates env base b} {stepRun : Evaluates env step s} {run : Inducts k M b s level value}
    (computed : ContextComputation context)
    (earlier : EvaluationTrace.EarlierTermOrigins (context := context)
      (.term (.indNat level targetRun motiveRun baseRun stepRun run)))
    (evaluated : SynthesizedInCapture context env (.indNat target motive base step level) value expected) :
    RuntimeOrigin context expected value := by
  cases evaluated with
  | synthesized capture fixed saved typing comparisons outputReplay _ =>
    cases typing with
    | indNat targetTyped motiveFormed oldZero baseTyped stepTyped oldTarget oldAtTarget =>
      have targetKnown := comparisons.forChild
        (.indNatTarget (t := targetTyped) (M := motiveFormed) (z := oldZero) (b := baseTyped)
          (s := stepTyped) (ev := oldTarget) (atTarget := oldAtTarget))
      have motiveKnown := comparisons.forChild
        (.indNatMotive (t := targetTyped) (M := motiveFormed) (z := oldZero) (b := baseTyped)
          (s := stepTyped) (ev := oldTarget) (atTarget := oldAtTarget))
      have baseKnown := comparisons.forChild
        (.indNatBase (t := targetTyped) (M := motiveFormed) (z := oldZero) (b := baseTyped)
          (s := stepTyped) (ev := oldTarget) (atTarget := oldAtTarget))
      have stepKnown := comparisons.forChild
        (.indNatStep (t := targetTyped) (M := motiveFormed) (z := oldZero) (b := baseTyped)
          (s := stepTyped) (ev := oldTarget) (atTarget := oldAtTarget))
      have checkedTarget := CheckedInCapture.checked capture fixed saved targetTyped targetKnown
        (fun _ => RelatedTypeAt.nat) .nat targetRun
      have trackedTarget := checkedTarget.track
        ((earlier (.single (.inductionTarget (target := targetRun) (motive := motiveRun)
          (base := baseRun) (step := stepRun) (run := run)))).check checkedTarget)
      have trackedMotive := capture.trackMotive fixed saved motiveFormed motiveKnown (fun _ => RelatedTypeAt.nat)
        .nat motiveRun computed ((earlier (.single (.inductionMotive (target := targetRun) (motive := motiveRun)
          (base := baseRun) (step := stepRun) (run := run)))).synthesize)
      obtain ⟨_, atZero⟩ := trackedMotive.motiveApplies TrackedOperand.zero computed
      obtain ⟨_, atTarget⟩ := trackedMotive.motiveApplies trackedTarget computed
      have oldMotive := motiveFormed.evaluates.reevaluates motiveRun capture.original
      have checkedBase := CheckedInCapture.checked capture fixed saved baseTyped baseKnown (fun sub =>
        (motiveFormed.stableOperand motiveKnown (fun _ => RelatedTypeAt.nat) sub).motiveFiber
          (StableOperand.zero sub) oldZero) (oldZero.reevaluates atZero oldMotive .zero) baseRun
      have checkedStep := CheckedInCapture.checked capture fixed saved stepTyped stepKnown (fun sub =>
        (motiveFormed.stableOperand motiveKnown (fun _ => RelatedTypeAt.nat) sub).inductionStep)
        (RelatedMotive.stepTypeReplay oldMotive) stepRun
      have trackedBase := checkedBase.track
        ((earlier (.single (.inductionBase (target := targetRun) (motive := motiveRun)
          (base := baseRun) (step := stepRun) (run := run)))).check checkedBase)
      have trackedStep := checkedStep.track
        ((earlier (.single (.inductionStep (target := targetRun) (motive := motiveRun)
          (base := baseRun) (step := stepRun) (run := run)))).check checkedStep)
      cases outputReplay.deterministic
        (oldAtTarget.reevaluates atTarget oldMotive (oldTarget.reevaluates targetRun capture.original))
      exact (run.track computed trackedTarget trackedMotive trackedBase trackedStep atZero atTarget
        (fun path => earlier (.tail path (.inductionRun (target := targetRun) (motive := motiveRun)
          (base := baseRun) (step := stepRun) (run := run))))).origin

end Tartlet.Proofs
